"""Write a concrete all-lanes strict-arithmetic probe from the original DFS prefix.

Grid indices are recomputed by the Lean checker. Packed weights are witnesses;
the exported arithmetic probe alone does not certify their relation to log.
"""
from argparse import ArgumentParser
from array import array
from pathlib import Path
import struct
from cross_leaf_bench import J, K, T, B, V, Lanes, strict_prefix, scalar, scalar_trunc, ceil_sqrt

def generate(preflight, output, n, model=False):
    b=(preflight/'tables.bin').read_bytes()
    threshold,=struct.unpack_from('<q',b)
    assert threshold==V
    rows=[list(struct.iter_unpack('<qq',b[8+144*i:8+144*(i+1)])) for i in range(30)]
    tab=array('i');tab.frombytes(b[8+30*144:])
    with (preflight/'tree.raw').open('rb') as f: data=strict_prefix(f,n)
    assert len(data)==n
    ms=[];hs=[];rad=[];ias=[];ws=[];margins=[]
    for offset,box in data:
        assert all((y-x)%2==0 and -J<=x<=y<=J for x,y in box),offset
        m=[(x+y)//2 for x,y in box]; h=[(y-x)//2 for x,y in box]
        den=J*J+sum(u*u for u in m)
        ixs=[]; wv=[]
        for r in rows:
            ar,ai=[scalar_trunc(sum(x*p[c] for x,p in zip([J]+m,r)),19) for c in (0,1)]
            sq=(ar*ar+ai*ai)//T
            ix=min(K,max(1,((sq+14)*8*K+den-1)//den))
            ixs.append(ix); wv.append(tab[ix-1])
        ms.append([v+J for v in m]); hs.append(h); rad.append(ceil_sqrt(sum(v*v for v in h)))
        ias.append(ixs); ws.append(wv); margins.append(scalar(box,rows,tab))
    assert min(margins)>0
    ops=Lanes(n)
    def fmt(a):
        return '['+',\n'.join(hex(ops.pack(v)) for v in zip(*a))+']'
    text=['import PN4.CrossLeafFull','namespace PN4.CrossLeaf.Full.Probe'+str(n),
          'set_option maxHeartbeats 0','set_option maxRecDepth 100000',
          f'def batch : Batch := ⟨{n},',fmt(ms)+',',fmt(hs)+',',
          f'{hex(ops.pack(rad))},',fmt(ias)+',',fmt(ws)+'⟩',
          'theorem numeric : check batch = true := by decide +kernel','#print axioms numeric',
          'end PN4.CrossLeaf.Full.Probe'+str(n)]
    if model:
        text=['import PN4.CrossLeafComputed','namespace PN4.CrossLeaf.Full.ModelProbe'+str(n),
              'set_option maxHeartbeats 0','set_option maxRecDepth 100000',
              'def mids : List Nat := '+fmt(ms),'def widths : List Nat := '+fmt(hs),
              f'def radius : Nat := {hex(ops.pack(rad))}',
              f'theorem numeric : checkModel {n} mids widths radius = true := by decide +kernel',
              '#print axioms numeric','end PN4.CrossLeaf.Full.ModelProbe'+str(n)]
    output.write_text('\n'.join(text)+'\n',encoding='utf8')
    return data[-1][0],min(margins)

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('preflight',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('n',type=int)
    p.add_argument('--model',action='store_true')
    a=p.parse_args()
    print('last offset, minimum scalar numerator:',generate(a.preflight,a.output,a.n,a.model))
