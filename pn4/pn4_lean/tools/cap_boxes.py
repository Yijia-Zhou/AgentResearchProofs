"""Reconstruct the independent archive's cap boxes and verify rational projection
enclosures using scaled integer centre components. Optional Lean blocks are
kernel-reducible and use the same bounded-integer geometry.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from io import BytesIO
from itertools import combinations
import cmath
import json
from math import ceil, isqrt, sqrt
from pathlib import Path
import struct
from zipfile import ZipFile
from zlib import decompress

SCALE = 10**9
ERROR = 10
ROOT = [(0,16384),(0,10240),(0,16384),(-10240,10240),(-16384,16384),(-16384,16384),(-4736,4736),(-4736,4736)]

def ceil_sqrt(n):
    return isqrt(n - 1) + 1 if n > 0 else 0

def make_row(c):
    xi = cmath.exp(2j*cmath.pi/5)
    b,j,k,l = c
    def col(n,x):
        return complex(n==x) if b==0 else xi**(((b-1)*x*x+n*x)%5)/sqrt(5)
    return [(round(SCALE*v.real), round(SCALE*v.imag)) for v in
            ((col(j,x)-xi**l*col(k,x))/sqrt(2) for x in range(5))]

def radii(box,row):
    mids=[((a+b)//2) for a,b in box]
    half=[((b-a)//2) for a,b in box]
    assert all(2*m==a+b for m,(a,b) in zip(mids,box))
    xs=[16384]+mids[::2]
    ys=[0]+mids[1::2]
    real=sum(r*x+i*y for (r,i),x,y in zip(row,xs,ys))
    imag=sum(r*y-i*x for (r,i),x,y in zip(row,xs,ys))
    err=ERROR*sum(map(abs,xs+ys))
    low=max(0,abs(real)-err)**2+max(0,abs(imag)-err)**2
    mass=sum(v*v for v in xs+ys)
    # Projection's squared magnitude is bounded below by low / SCALE^2
    perp=max(0,mass*SCALE*SCALE-low)
    U=ceil_sqrt((4096*perp+SCALE**2-1)//SCALE**2)
    H=ceil_sqrt(4096*sum(v*v for v in half))
    L=16384**2+sum(max(0,a,-b)**2 for a,b in box)
    spare=4096*L-90*(U+H)**2
    return U,H,spare

def walk(archive):
    data=archive.read_bytes()
    assert sha256(data).hexdigest()=='e33248ff2f133b1eefe4c3523bde6cd5e487a90741ad9257be2c0273f76e9b96'
    with ZipFile(BytesIO(data)) as z:
        evidence=decompress(z.read('evidence/leaf.bin.z'))
        cs=json.loads(z.read('evidence/centers.json'))
        with ZipFile(BytesIO(z.read('PN4_global_certificate.zip'))) as inner:
            tree=decompress(inner.read('global.tree.z'))
    rows=[make_row(c) for c in cs]
    offset=ordinal=0
    box=ROOT.copy()
    def visit(prefix):
        nonlocal offset,ordinal
        at=offset
        if prefix:
            axis=max(range(8),key=lambda i:box[i][1]-box[i][0])
        else:
            axis=tree[offset]
            offset+=1
        if axis < 8:
            a,b=box[axis]
            c=(a+b)//2
            box[axis]=(a,c)
            yield from visit(max(0,prefix-1))
            box[axis]=(c,b)
            yield from visit(max(0,prefix-1))
            box[axis]=(a,b)
        else:
            why=evidence[9*ordinal]
            ordinal+=1
            if axis==10:
                j=why-64
                assert 0<=j<len(rows)
                u,h,spare=radii(box,rows[j])
                assert spare>=0,(at,j,spare)
                yield at,j,cs[j],rows[j],box.copy(),u,h,spare
    yield from visit(8)
    assert offset==len(tree) and ordinal*9==len(evidence)

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('archive',type=Path)
    p.add_argument('--summary',type=Path)
    p.add_argument('--out',type=Path)
    p.add_argument('--count',type=int)
    args=p.parse_args()
    counts=Counter()
    worst=None
    records=[]
    for at,num,c,row,box,u,h,spare in walk(args.archive):
        counts[num]+=1
        if worst is None or spare<worst[0]: worst=(spare,at)
        if args.out:
            records.append((at,num,c,row,box,u,h))
        if args.count and sum(counts.values())==args.count: break
    summary={'checked_in_python':sum(counts.values()),'centres_used':dict(counts),'minimum_margin':worst[0],'record':worst[1]}
    print(json.dumps(summary))
    if args.summary: args.summary.write_text(json.dumps(summary,indent=2)+'\n',encoding='utf8')
    if args.out:
        labels=sorted({num for _,num,*_ in records})
        tagmap={i:k for k,i in enumerate(labels)}
        text=['import PN4.LocalCapInteger','namespace PN4.Local.CapBoxes', 'set_option maxRecDepth 100000','set_option maxHeartbeats 0']
        pairnames=list(combinations(range(5),2))
        for i in labels:
            _,num,c,row,*_=next(r for r in records if r[1]==i)
            b,j,k,l=c
            text += [f'def row{i} : IntRow := !['+','.join(f'({a},{b})' for a,b in row)+']',
                     f'def label{i} : PN4.Equality.Label := ({b},{pairnames.index((j,k))},{l})',
                     f'theorem calibrated{i} : calibrated label{i} row{i} = true := by decide +kernel']
        for at,num,_,_,box,u,h in records:
            text.append(f'def box{at} : PN4.Certificate.Box := ['+','.join(f'({a},{b})' for a,b in box)+']')
            text.append(f'theorem cap{at} : intCheck row{num} box{at} {u} {h} = true := by decide +kernel')
        text.append('end PN4.Local.CapBoxes')
        args.out.write_text('\n'.join(text)+'\n',encoding='utf8')

if __name__=='__main__':
    main()

