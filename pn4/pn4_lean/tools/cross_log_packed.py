"""Check the 128-bit-lane cubic implementation against its signed scalar polynomial."""
import json
from pathlib import Path
from time import perf_counter
from cross_leaf_bench import Lanes
from cross_log_model import model

def packed(p,ix,log2,rows):
    one=p.unit
    ge=lambda x,y: ((p.guard+x-y)>>96)&one
    m=ix;e=0
    for k in [16,8,4,2,1]:
        f=ge(((1<<(19-k))-1)*one,m)
        m=m+(((m<<k)-m)&p.spread(f));e+=k*f
    j=(m>>14)&(15*one)
    flags=[one]
    for k in [3,2,1,0]:
        sel=(j>>k)&one
        flags=[v for u in flags for v in [u-(u&sel),u&sel]]
    cs=sum(f*sum(v<<(k*32) for k,v in enumerate(row)) for f,row in zip(flags,rows))
    coeff=lambda k:(cs>>(k*32))&(((1<<32)-1)*one)
    h=m&((2**14-1)*one)
    bits=p.masks(h,14)
    def q(z): return (p.product(z,bits)>>18)&((2**32-1)*one)
    r2=coeff(2)-q(coeff(3))
    r1=coeff(1)-q(r2)
    lhs=e*log2
    rhs=coeff(0)+q(r1)+2048*one
    return ((p.sub(lhs,rhs)&p.spread(ge(lhs,rhs)))>>12)&((2**24-1)*one)

if __name__=='__main__':
    root=Path(__file__).resolve().parents[1]
    receipt=json.loads((root/'certificates/cross-log-model.json').read_text(encoding='utf-8'))
    lg,rs=receipt['log2'],receipt['coefficients']
    n=512
    p=Lanes(n)
    t=perf_counter()
    for pos in range(1,262145,n):
        xs=range(pos,pos+n)
        assert p.unpack(packed(p,p.pack(xs),lg,rs))==[model(x,lg,rs) for x in xs]
    result=dict(all_grid_indices=262144,lanes=n,seconds=perf_counter()-t,
                evidence='external comparison against scalar signed cubic, including all dyadic endpoints')
    print(result)
    (root/'certificates/cross-log-packed-python.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
