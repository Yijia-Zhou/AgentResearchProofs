"""Generate resumable, mathematically interpreted PN4.ProofTree subtrees from original records.

Example (from pn4_lean):
  python tools/cert_prooftree.py ../pn4_global_review/PN4_global_independent_review.zip --start 1 --count 1 --out certificates/proofs
  lake env lean certificates/proofs/Chunk000001.lean
The default 64-leaf split is identical to certificates/chunks.csv.
"""
import argparse
from array import array
from bisect import bisect_right
import cmath
from functools import lru_cache
from itertools import combinations
from io import BytesIO
from hashlib import sha256
import json
from math import sqrt
from pathlib import Path
from zipfile import ZipFile
from zlib import decompress
from decimal import Decimal,localcontext
from cap_boxes import make_row,radii
from cert_samples import ROOT,J,T,K,B,half,pair_list,row

PAIRS=list(combinations(range(5),2))

@lru_cache(maxsize=K)
def weight(ix):
    if ix==K:
        return 0
    with localcontext() as ctx:
        ctx.prec=46
        log = -(Decimal(ix)/K).ln()
        n=int(log.next_minus()*B)
        return n-1 if Decimal(n)>log*B-Decimal('1e-35') else n


def weights(rows,box):
    m=[J]+[(a+b)//2 for a,b in box]
    n=sum(x*x for x in m)
    def trunc(x):
        return (1 if x>=0 else -1)*(abs(x)//524288)
    ws=[]
    for coeff in rows:
        r=trunc(sum(x*re for x,(re,im) in zip(m,coeff)))
        i=trunc(sum(x*im for x,(re,im) in zip(m,coeff)))
        s=(r*r+i*i)//T
        ix=min(K,max(1,((s+14)*8*K+n-1)//n))
        ws.append(f'⟨{ix},{weight(ix)}⟩')
    return '['+','.join(ws)+']'


def domain_test(why):
    if 1<=why<=3: return f'(.disk {why-1})'
    if 4<=why<=5: return f'(.sector {why-4})'
    if 6<=why<=8: return f'(.computational {why-6})'
    if why==9: return '.large'
    if 10<=why<=34: return f'(.column {(why-10)//5} {(why-10)%5})'
    raise ValueError(why)


class Archive:
    def __init__(self,archive,max_leaves):
        data=archive.read_bytes()
        if sha256(data).hexdigest()!='e33248ff2f133b1eefe4c3523bde6cd5e487a90741ad9257be2c0273f76e9b96':
            raise ValueError('Unexpected review archive')
        with ZipFile(BytesIO(data)) as outer:
            self.evidence=decompress(outer.read('evidence/leaf.bin.z'))
            self.centers=json.loads(outer.read('evidence/centers.json'))
            with ZipFile(BytesIO(outer.read('PN4_global_certificate.zip'))) as inner:
                self.raw=decompress(inner.read('global.tree.z'))
        self.ends=ends=array('I',[0])*len(self.raw)
        for i in reversed(range(len(ends))):
            tag=self.raw[i]
            assert tag<=10
            ends[i]=i+1 if tag>=8 else ends[ends[i+1]]
        self.starts=starts=[0]
        for _ in range(256):
            starts.append(ends[starts[-1]])
        assert starts[-1]==len(self.raw)
        self.chunks=[]
        ordinal=0
        def partition(i):
            nonlocal ordinal
            n=(ends[i]-i+1)//2
            if n<=max_leaves:
                self.chunks.append((i,n,ordinal))
                ordinal+=n
            else:
                partition(i+1)
                partition(ends[i+1])
        for i in starts[:-1]:
            partition(i)
        assert ordinal==6584630 and ordinal*9==len(self.evidence)
        xi=cmath.exp(2j*cmath.pi/5)
        cols=[[complex(x==k) for x in range(5)] for k in range(5)]
        cols += [[xi**((a*x*x+k*x)%5)/sqrt(5) for x in range(5)] for a in range(5) for k in range(5)]
        self.rows=[row(c) for c in cols]
        self.center_rows=[make_row(c) for c in self.centers]

    def locate(self,off):
        block=bisect_right(self.starts,off)-1
        pos=self.starts[block]
        box=ROOT
        path=[]
        for bit in f'{block:08b}':
            axis=max(range(8),key=lambda j:box[j][1]-box[j][0])
            r=bit=='1'
            path.append((axis,str(r).lower()))
            box=half(box,axis,r)
        while pos!=off:
            axis=self.raw[pos]
            assert axis<8
            r=off>=self.ends[pos+1]
            path.append((axis,str(r).lower()))
            box=half(box,axis,r)
            pos=self.ends[pos+1] if r else pos+1
        return path,box

    def module(self,index,dest):
        start,n,ordinal=self.chunks[index]
        first_ordinal=ordinal
        path,box=self.locate(start)
        def visit(off,b):
            nonlocal ordinal
            tag=self.raw[off]
            if tag<8:
                l=visit(off+1,half(b,tag,False))
                r=visit(self.ends[off+1],half(b,tag,True))
                return f'(.split {tag} {l} {r})'
            why=self.evidence[9*ordinal]
            ordinal+=1
            if tag==8:
                assert why==40
                return f'(.strict {weights(self.rows,b)})'
            if tag==9:
                return f'(.domain {domain_test(why)})'
            assert tag==10
            num=why-64
            assert 0<=num<len(self.centers)
            basis,j,k,l=self.centers[num]
            coeff=self.center_rows[num]
            u,h,spare=radii(b,coeff)
            assert spare>=0
            return f'(.cap ({basis},{PAIRS.index((j,k))},{l}) !{pair_list(coeff)} {u} {h})'
        tree=visit(start,box)
        assert ordinal==first_ordinal+n
        doc=f"""import PN4.Checker
namespace PN4.Archive.Chunk{index}
open Certificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- DFS offset {start}, includes {n} original leaves. -/
def input : Box := {pair_list(box)}
def path : List (Nat × Bool) := {pair_list(path)}
def witness : ProofTree := {tree}
theorem located : descend root path = input := by decide +kernel
theorem accepted : verifyBox input witness = true := by decide +kernel
theorem safe : BoxSafe input := verifyBox_sound input witness (by decide +kernel) accepted
#print axioms safe
end PN4.Archive.Chunk{index}
"""
        dest.write_bytes(doc.encode('utf-8'))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive',type=Path)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--start',type=int,default=0)
    p.add_argument('--count',type=int,default=1)
    p.add_argument('--max-leaves',type=int,default=64)
    a=p.parse_args()
    if a.max_leaves<1 or a.count<1 or a.start<0:
        p.error('positive max-leaves/count and nonnegative start required')
    review=Archive(a.archive,a.max_leaves)
    if a.start+a.count>len(review.chunks):
        p.error(f'range exceeds {len(review.chunks)} subtrees')
    a.out.mkdir(parents=True,exist_ok=True)
    for index in range(a.start,a.start+a.count):
        review.module(index,a.out/f'Chunk{index:06d}.lean')
    print(f'Wrote subtrees {a.start}..{a.start+a.count-1} of {len(review.chunks)}.')
