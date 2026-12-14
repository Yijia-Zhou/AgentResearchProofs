"""Small exact comparison of the 18-round packed grid quotient with scalar division."""
from argparse import ArgumentParser
from pathlib import Path
from random import Random
import struct
import json
from cross_leaf_bench import J,K,Lanes,strict_prefix,scalar_trunc


def indices_packed(one,s,den):
    rem=(s<<21)+29360127*one
    q=one
    guard=one<<96
    for k in reversed(range(18)):
        threshold=den<<k
        take=((guard+rem-threshold)>>96)&one
        rem-=threshold&((take<<96)-take)
        q+=take<<k
    return q


def check(ns,ss):
    o=Lanes(len(ns))
    result=o.unpack(indices_packed(o.unit,o.pack(ss),o.pack(ns)))
    want=[min(K,max(1,((s+14)*8*K+n-1)//n)) for s,n in zip(ss,ns)]
    if result!=want:
        raise ValueError(next((i,ns[i],ss[i],result[i],want[i]) for i in range(len(ns)) if result[i]!=want[i]))
    return len(ns)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('preflight',type=Path);p.add_argument('--report',type=Path)
    a=p.parse_args()
    rng=Random(24198)
    tested=0
    for size in (0,1,2,17,64,128):
        tested+=check([1 if i%2 else 2**32-1 for i in range(size)],
                      [2**32-1 if i%2 else 0 for i in range(size)])
        tested+=check([rng.randrange(1,2**32) for i in range(size)],
                      [rng.randrange(2**32) for i in range(size)])
    pairs=[]
    for boundary in (1,2,3,65535,131072,K-1,K,K+1):
        for d in (-1,0,1):
            pairs.append((J*J,boundary*128-14+d))
    tested+=check(*zip(*pairs))
    with (a.preflight/'tables.bin').open('rb') as f:
        f.read(8)
        rows=[list(struct.iter_unpack('<qq',f.read(144))) for _ in range(30)]
    with (a.preflight/'tree.raw').open('rb') as f:
        originals=strict_prefix(f,64)
    mids=[[J]+[(l+h)//2 for l,h in b] for _,b in originals]
    ns=[sum(x*x for x in m) for m in mids]
    physical=0
    for row in rows:
        ss=[]
        for m in mids:
            ar,ai=[scalar_trunc(sum(v*t[c] for v,t in zip(m,row)),19) for c in (0,1)]
            ss.append((ar*ar+ai*ai)>>25)
        if not all(0<=s<2**32 for s in ss): raise ValueError('Input range')
        physical+=check(ns,ss)
    report=dict(source='Windows CPython exact arithmetic',real_boxes=len(originals),
                first_offset=originals[0][0],last_offset=originals[-1][0],
                real_column_indices_matched=physical,additional_edge_random_cases=tested,rounds=18)
    print(json.dumps(report))
    if a.report:a.report.write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')


if __name__=='__main__':
    main()
