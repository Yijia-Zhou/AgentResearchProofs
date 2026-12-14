"""Cross-leaf fixed-width arithmetic benchmark for the PN4 strict checker.

Each slot is one actual closed box. All products of two varying slot values use
bit-plane broadcasts, except for table gather and integer square root, whose
inputs and outputs are explicitly unpacked. This is a timing experiment.
"""
from argparse import ArgumentParser
from array import array
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
from statistics import median
import struct
from time import perf_counter

J, A, T, K, B, V = 16384, 1<<30, 1<<25, 1<<18, 1<<20, 238453079
ROOT = [(0,J),(0,10240),(0,J),(-10240,10240),(-J,J),(-J,J),(-4736,4736),(-4736,4736)]
WIDTH, PAYLOAD = 128, 96
ALL_STRICT = 5387228


def strict_prefix(stream, size):
    box, result = ROOT.copy(), []
    def visit(depth):
        if len(result) == size:
            return
        if depth < 8:
            axis = max(range(8), key=lambda j:box[j][1]-box[j][0])
        else:
            raw = stream.read(1)
            if not raw: raise EOFError
            axis = raw[0]
        if axis >= 8:
            if axis == 8: result.append((stream.tell()-1,box.copy()))
            elif axis not in (9,10): raise ValueError(axis)
            return
        lo, hi = box[axis]
        mid = (lo+hi)//2
        box[axis]=(lo,mid)
        visit(depth+1)
        box[axis]=(mid,hi)
        visit(depth+1)
        box[axis]=(lo,hi)
    visit(0)
    return result


class Lanes:
    def __init__(self, n):
        self.n = n
        self.unit = ((1 << (WIDTH*n))-1)//((1<<WIDTH)-1)
        self.modulus = 1<<PAYLOAD
        self.mask = (self.modulus-1)*self.unit
        self.guard = self.modulus*self.unit
        self.small_masks = [((1<<k)-1)*self.unit for k in range(PAYLOAD+1)]

    def const(self,v):
        return (v % self.modulus)*self.unit

    def pack(self,vs):
        return int.from_bytes(b''.join((v%self.modulus).to_bytes(16,'little') for v in vs),'little')

    def unpack(self,x):
        bs = x.to_bytes(16*self.n,'little')
        return [int.from_bytes(bs[j:j+16],'little') for j in range(0,len(bs),16)]

    def sub(self,x,y):
        return (self.guard+x-y)&self.mask

    def shl(self,x,k):
        return (x&self.small_masks[PAYLOAD-k])<<k

    def shr(self,x,k):
        return (x>>k)&self.small_masks[PAYLOAD-k]

    def scalar(self,x,c):
        if c < 0: return self.sub(0,self.scalar(x,-c))
        if c == 0: return 0
        k = (c & -c).bit_length()-1
        factor = c>>k
        assert factor < 1<<(WIDTH-PAYLOAD)
        return self.shl((x*factor)&self.mask,k)

    def sign(self,x):
        return (x>>(PAYLOAD-1))&self.unit

    @staticmethod
    def spread(flag):
        return (flag<<PAYLOAD)-flag

    def apply_sign(self,x,flag):
        return ((x^self.spread(flag))+flag)&self.mask

    def absolute(self,x):
        return self.apply_sign(x,self.sign(x))

    def trunc(self,x,k):
        f = self.sign(x)
        return self.apply_sign(self.shr(self.apply_sign(x,f),k),f)

    def masks(self,y,bits):
        return [self.spread((y>>k)&self.unit) for k in reversed(range(bits))]

    def product(self,x,planes):
        acc = 0
        for mask in planes:
            acc = ((acc<<1)+(x&mask))&self.mask
        return acc

    def squared(self,x,bits):
        z = self.absolute(x)
        return self.product(z,self.masks(z,bits))

    def quotient(self,s,n):
        # min(K, floor(((s+14)*8*K+n-1)/n)). The input is nonnegative
        # and has positive numerator, so the lower clamp to 1 is redundant.
        rem = self.shl(s+self.const(14),21)+n-self.unit
        result = 0
        for k in reversed(range(19)):
            threshold = n<<k
            flags = ((self.guard+rem-threshold)>>PAYLOAD)&self.unit
            rem -= threshold&self.spread(flags)
            result += flags<<k
        out_of_range = (result>>18)&self.unit
        return (result&~self.spread(out_of_range))+(out_of_range<<18)

    def band_sum(self,items):
        return sum(items)&self.mask


def ceil_sqrt(x):
    return isqrt(x-1)+1 if x else 0


def scalar_trunc(x,k):
    return -(abs(x)>>k) if x < 0 else x>>k


def scalar(box,rows,table):
    ms=[(a+b)//2 for a,b in box]
    hs=[(b-a)//2 for a,b in box]
    n=J*J+sum(v*v for v in ms)
    hh=sum(v*v for v in hs)
    sw=se=0
    grad=[0]*8
    for row in rows:
        ar,ai=[scalar_trunc(sum(v*p[c] for v,p in zip([J]+ms,row)),19) for c in (0,1)]
        s=(ar*ar+ai*ai)>>25
        ix=min(K,max(1,((s+14)*8*K+n-1)//n))
        w=table[ix-1]
        sw+=w; se+=w*s
        for j,(cr,ci) in enumerate(row[1:]):
            grad[j]+=w*scalar_trunc(cr*ar+ci*ai,30)
    err=J*(4*sw+B)
    pen=sum((abs(J*g-V*m*B)+err)*h for g,m,h in zip(grad,ms,hs))
    return 6*(J*J*(se-14*sw)-V*n*B-2*pen-13*B*T*hh)-B*T*J*ceil_sqrt(hh)


def cross(boxes,rows,table):
    ops=Lanes(len(boxes)); C=ops.const
    m=[ops.pack((box[j][0]+box[j][1])//2 for box in boxes) for j in range(8)]
    h=[ops.pack((box[j][1]-box[j][0])//2 for box in boxes) for j in range(8)]
    n=C(J*J)+ops.band_sum(ops.squared(v,15) for v in m)
    hh=ops.band_sum(ops.squared(v,15) for v in h)
    rad=ops.pack(ceil_sqrt(v) for v in ops.unpack(hh))
    sw=se=0
    grad=[0]*8
    timing=dict.fromkeys(('amplitudes','energy_index','lookup','directions','weighted_products'),0.)
    for row in rows:
        now=perf_counter()
        ar,ai=[ops.trunc(ops.band_sum([C(J*row[0][c])]+
               [ops.scalar(v,p[c]) for v,p in zip(m,row[1:])]),19) for c in (0,1)]
        tick=perf_counter();timing['amplitudes']+=tick-now
        s=ops.shr(ops.squared(ar,28)+ops.squared(ai,28),25)
        ix=ops.quotient(s,n)
        now=perf_counter();timing['energy_index']+=now-tick
        w=ops.pack(table[i-1] for i in ops.unpack(ix))
        tick=perf_counter();timing['lookup']+=tick-now
        ds=[ops.trunc((ops.scalar(ar,r)+ops.scalar(ai,i))&ops.mask,30) for r,i in row[1:]]
        now=perf_counter();timing['directions']+=now-tick
        masks=ops.masks(w,24)
        sw+=w;se+=ops.product(s,masks)
        for j,d in enumerate(ds):
            grad[j]=(grad[j]+ops.product(d,masks))&ops.mask
        timing['weighted_products']+=perf_counter()-now
    err=ops.shl((sw<<2)+C(B),14)
    pen=ops.band_sum(ops.product(ops.absolute(ops.sub(ops.shl(g,14),ops.scalar(ms,V*B)))+err,
                                ops.masks(hw,15)) for g,ms,hw in zip(grad,m,h))
    out=ops.sub(ops.scalar(ops.sub(ops.sub(ops.sub(ops.shl(ops.sub(se,14*sw),28),
                   ops.scalar(n,V*B)),ops.shl(pen,1)),ops.scalar(hh,13*B*T)),6),ops.scalar(rad,B*T*J))
    return [v if v<1<<(PAYLOAD-1) else v-ops.modulus for v in ops.unpack(out)],timing


def hybrid(boxes,rows,table):
    """Mirror PN4.CrossLeaf.Hybrid with scalar projection/lookup and final margin."""
    ops=Lanes(len(boxes)); one=ops.unit
    ms=[[(a+b)//2 for a,b in box] for box in boxes]
    hs=[[(b-a)//2 for a,b in box] for box in boxes]
    ns=[J*J+sum(v*v for v in m) for m in ms]
    mx=[J*one]+[ops.pack(m[j]+J for m in ms)-J*one for j in range(8)]
    sw=se=0;ds=[0]*8
    for row in rows:
        rr,ii=[(1<<50)*one+sum(x*p[k] for x,p in zip(mx,row)) for k in (0,1)]
        ars=[scalar_trunc(x-(1<<50),19) for x in ops.unpack(rr)]
        ais=[scalar_trunc(x-(1<<50),19) for x in ops.unpack(ii)]
        ar=ops.pack(x+(1<<30) for x in ars)-(1<<30)*one
        ai=ops.pack(x+(1<<30) for x in ais)-(1<<30)*one
        ss=[(x*x+y*y)>>25 for x,y in zip(ars,ais)]
        ws=[table[min(K,max(1,((s+14)*8*K+n-1)//n))-1] for s,n in zip(ss,ns)]
        wp=ops.pack(ws); planes=ops.masks(wp,24)
        sw+=wp;se+=ops.pack(s*w for s,w in zip(ss,ws))
        low=((1<<30)-1)*one
        for j,(cr,ci) in enumerate(row[1:]):
            v=(1<<62)*one+ar*cr+ai*ci
            q=((v>>30)&(((1<<34)-1)*one))+((one-((v>>62)&one)) & ((((v&low)+low)>>30)&one))
            ds[j]+=ops.product(q,planes)
    weights,energies=ops.unpack(sw),ops.unpack(se)
    grads=list(zip(*(ops.unpack(k) for k in ds)))
    out=[]
    for m,h,n,sw,se,grad in zip(ms,hs,ns,weights,energies,grads):
        hh=sum(v*v for v in h); err=J*(4*sw+B)
        pen=sum((abs(J*(g-(1<<32)*sw)-V*v*B)+err)*a for g,v,a in zip(grad,m,h))
        out.append(6*(J*J*(se-14*sw)-V*n*B-2*pen-13*B*T*hh)-B*T*J*ceil_sqrt(hh))
    return out


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('preflight',type=Path)
    p.add_argument('--sizes',type=int,nargs='+',default=[16,64,256,1024])
    p.add_argument('--repeats',type=int,default=3)
    p.add_argument('--report',type=Path)
    a=p.parse_args()
    binary=(a.preflight/'tables.bin').read_bytes()
    threshold,=struct.unpack_from('<q',binary)
    assert threshold==V
    rows=[list(struct.iter_unpack('<qq',binary[8+144*j:8+144*(j+1)])) for j in range(30)]
    raw=binary[8+144*30:]
    assert sha256(raw).hexdigest()=='8c1f9df1e5220c3966640576322df16d4e2dcc336c4d5574904d2f77b65ac5f2'
    table=array('i');table.frombytes(raw)
    with (a.preflight/'tree.raw').open('rb') as f: records=strict_prefix(f,max(a.sizes))
    assert len(records)==max(a.sizes) and all(a<=b and (a+b)%2==0 for _,box in records for a,b in box)
    result=[]
    for size in a.sizes:
        boxes=[b for _,b in records[:size]]
        t=perf_counter()
        reference=[scalar(b,rows,table) for b in boxes]
        scalar_s=perf_counter()-t
        times=[];phases=[]
        for _ in range(a.repeats):
            t=perf_counter(); vs,phase=cross(boxes,rows,table); times.append(perf_counter()-t); phases.append(phase)
            assert vs==reference and min(vs)>0, size
        hybrid_times=[]
        for _ in range(a.repeats):
            t=perf_counter(); vs=hybrid(boxes,rows,table); hybrid_times.append(perf_counter()-t)
            assert vs==reference,size
        hybrid_time=median(hybrid_times)
        elapsed=median(times)
        result.append(dict(lanes=size, first_source_offset=records[0][0],
            last_source_offset=records[size-1][0],scalar_seconds=scalar_s,
            cross_seconds_median=elapsed,hybrid_seconds_median=hybrid_time,
            projected_hybrid_python_hours=ALL_STRICT*hybrid_time/(3600*size),phase_seconds_median={k:median(q[k] for q in phases) for k in phases[0]},
            extrapolated_python_hours=ALL_STRICT*elapsed/(3600*size),speedup_vs_same_python=scalar_s/elapsed))
    doc=dict(measurement='native Windows CPython; not a Lean benchmark',source='first strict leaves in original DFS order',
             payload_bits=PAYLOAD,slot_bits=WIDTH,repeats=a.repeats,results=result)
    out=json.dumps(doc,indent=2);print(out)
    if a.report: a.report.write_text(out+'\n',encoding='utf8')


if __name__=='__main__':
    main()
