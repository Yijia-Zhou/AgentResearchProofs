"""Native CPython timing and witness sizes for authenticating PN4 table queries
with anchored, reversible Beneš routing. This experiment does not build Lean.
"""
import argparse
from array import array
import json
from pathlib import Path
from statistics import median
import struct
from time import perf_counter
from cross_leaf_bench import J,K,scalar_trunc,strict_prefix

W = 64
TAG = 43
VMASK = (1<<24)-1
DMASK = (1<<TAG)-1


def repeat(bits,stride,n):
    return bits*(((1<<(stride*n))-1)//((1<<stride)-1)) if n else 0


def pack(values):
    return int.from_bytes(b''.join(v.to_bytes(8,'little') for v in values),'little')


def route(perm):
    """One control bit per switch, in increasing lower-endpoint slot order."""
    n=len(perm); h=n.bit_length()-1
    if n!=1<<h:raise ValueError('Power-of-two network required')
    controls=[bytearray((n//2+7)//8) for _ in range(max(0,2*h-1))]
    def set_bit(stage,i,d):
        k=(i//(2*d))*d+i%d
        controls[stage][k//8]|=1<<(k%8)
    def visit(p,level,base,d):
        m=len(p)
        if m==1:return
        if m==2:
            if p[0]:set_bit(level,base,d)
            return
        inv=[0]*m
        for i,v in enumerate(p):inv[v]=i
        color=bytearray([2])*m
        for seed in range(m):
            if color[seed]!=2:continue
            stack=[seed];color[seed]=0
            while stack:
                i=stack.pop()
                for j in (i^1,inv[p[i]^1]):
                    if color[j]==2:
                        color[j]=1-color[i];stack.append(j)
        a=[0]*(m//2);b=[0]*(m//2)
        for j in range(m//2):
            u=2*j
            if color[u]:
                set_bit(level,base+u*d,d)
            if color[inv[u]]:
                set_bit(2*h-2-level,base+u*d,d)
            v=u+color[u]
            a[j]=p[v]//2;b[j]=p[v^1]//2
        visit(a,level+1,base,d*2);visit(b,level+1,base+d,d*2)
    visit(perm,0,0,1)
    return list(map(lambda x:int.from_bytes(x,'little'),controls))


def masks(n,d):
    """Dense control bits to bit zero of each lower endpoint of a d-switch."""
    lower=repeat((1<<(d*W))-1,2*d*W,n//(2*d))
    result=[]
    for j in reversed(range((n//2).bit_length()-1)):
        s=1<<j
        stride=W*s*(2 if s>=d else 1)
        m=repeat((1<<s)-1,stride,(n*W)//stride)
        result.append((stride-s,m if s>=d else m&lower))
    return result


def expand(c,stages):
    for shift,mask in stages:c=(c|(c<<shift))&mask
    return c


def apply_stage(x,bitmask,d):
    swap=(bitmask<<W)-bitmask
    delta=(x^(x>>(W*d)))&swap
    return x^delta^(delta<<(W*d))


def record(ix,v,anchor):
    return v+(ix<<24)+(anchor<<TAG)


def prepare(indices,table):
    anchors=sorted(set(indices))
    keys=[(ix,False) for ix in indices]+[(ix,True) for ix in anchors]
    n=1<<(len(keys)-1).bit_length()
    keys.extend([(1,True)]*(n-len(keys)))
    order=sorted(range(n),key=lambda j:(keys[j][0],not keys[j][1]))
    perm=[0]*n
    for dst,src in enumerate(order):perm[src]=dst
    controls=route(perm)
    values=[record(ix,table[ix-1],int(a)) for ix,a in keys]
    x=pack(values)
    expected=pack([values[s] for s in order])
    h=n.bit_length()-1
    ds=[1<<k for k in list(range(h))+list(reversed(range(h-1)))]
    configs={d:masks(n,d) for d in set(ds)}
    sparse=[expand(c,configs[d]) for c,d in zip(controls,ds)]
    unit=repeat(1,W,n); dmask=unit*DMASK
    lower_flags={d:unit&repeat((1<<(d*W))-1,2*d*W,n//(2*d)) for d in set(ds)}
    return anchors,x,expected,ds,configs,controls,sparse,unit,dmask,lower_flags


def anchored(x,unit,dmask):
    marks=(x>>TAG)&unit
    bad=((unit^marks)<<W)-(unit^marks)
    return bool(marks&1) and not ((x^(x<<W))&dmask&bad)


def time_median(fn,reps):
    ts=[]
    for _ in range(reps):
        t=perf_counter();v=fn();ts.append(perf_counter()-t)
    return v,median(ts)


def bench(indices,table,reps):
    start=perf_counter()
    anchors,x,expected,ds,configs,ctrl,sparse,unit,dmask,lower_flags=prepare(indices,table)
    generation=perf_counter()-start
    n=unit.bit_length()//W+1
    def verify(dense):
        result=x
        for j,d in enumerate(ds):
            flags=expand(ctrl[j],configs[d]) if dense else sparse[j]&lower_flags[d]
            result=apply_stage(result,flags,d)
        return result,anchored(result,unit,dmask)
    (result,ok),td=time_median(lambda:verify(True),reps)
    assert ok and result==expected
    (result,ok),ts=time_median(lambda:verify(False),reps)
    assert ok and result==expected
    corrupted=x^1
    for f,d in zip(sparse,ds):corrupted=apply_stage(corrupted,f,d)
    assert not anchored(corrupted,unit,dmask)
    # The source contains purely external candidate weights on all real query slots.
    # The independent anchors must be connected to the original table. Measure the
    # table extraction itself both for all queries and for the unique indices.
    words=[sum(v<<(24*j) for j,v in enumerate(table[k:k+128])) for k in range(0,len(table),128)]
    def lookup(ix):
        z=ix-1
        return (words[z//128]>>(24*(z%128)))&VMASK
    _,ta=time_median(lambda:[lookup(ix) for ix in indices],reps)
    _,tu=time_median(lambda:[lookup(ix) for ix in anchors],reps)
    return dict(queries=len(indices),distinct=len(anchors),distinct_table_words=len({(ix-1)//128 for ix in indices}),
                network_slots=n,padding=n-len(indices)-len(anchors),stages=len(ds),
                control_dense_bytes=((n//2)*len(ds)+7)//8,
                control_sparse_upper_bytes=(W*n*len(ds)+7)//8,
                query_weight_bytes=3*len(indices),anchor_index_min_bytes=(19*len(anchors)+7)//8,
                generation_s=generation,
                scalar_packed_table_all_s=ta,scalar_packed_table_unique_s=tu,
                verify_dense_switches_and_adjacency_s=td,
                verify_sparse_switches_and_adjacency_s=ts,
                dense_plus_unique_vs_scalar=(td+tu)/ta,sparse_plus_unique_vs_scalar=(ts+tu)/ta,
                note='timings exclude assembling the source and validating the proposed query index fields')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('preflight',type=Path);p.add_argument('--sizes',type=int,nargs='+',default=[16,64,256])
    p.add_argument('--repeats',type=int,default=3);p.add_argument('--out',type=Path)
    p.add_argument('--census-sizes',type=int,nargs='*',default=[],help='count indices and estimate buffer sizes without routing large batches')
    a=p.parse_args();binary=(a.preflight/'tables.bin').read_bytes();start=8+144*30
    rows=[list(struct.iter_unpack('<qq',binary[8+144*i:8+144*(i+1)])) for i in range(30)]
    table=array('i');table.frombytes(binary[start:])
    with (a.preflight/'tree.raw').open('rb') as f:records=strict_prefix(f,max(a.sizes+a.census_sizes))
    all_ix=[]
    for off,box in records:
        m=[J]+[(lo+hi)//2 for lo,hi in box];den=sum(x*x for x in m)
        for r in rows:
            re,im=[scalar_trunc(sum(a*b[t] for a,b in zip(m,r)),19) for t in (0,1)]
            s=(re*re+im*im)>>25
            all_ix.append(min(K,max(1,((s+14)*(1<<21)+den-1)//den)))
    results=[dict(boxes=n,last_offset=records[n-1][0],**bench(all_ix[:30*n],table,a.repeats)) for n in a.sizes]
    large=[]
    for n in a.census_sizes:
        qs=all_ix[:30*n]
        unique=len(set(qs))
        slots=1<<(len(qs)+unique-1).bit_length()
        stages=2*(slots.bit_length()-1)-1
        large.append(dict(boxes=n,queries=len(qs),unique_anchors=unique,last_offset=records[n-1][0],
                          slots=slots,stages=stages,control_dense_bytes=stages*slots//16,
                          packed_state_bytes=slots*W//8,all_sparse_controls_bytes=stages*slots*W//8,
                          unique_anchor_index_min_bytes=(19*unique+7)//8,
                          query_values_bytes=3*len(qs)))
    doc=dict(environment='native Windows CPython; not a Lean timing',width=W,results=results,
             larger_prefix_census=large)
    print(json.dumps(doc,indent=2))
    if a.out:a.out.write_text(json.dumps(doc,indent=2)+'\n',encoding='utf8')


if __name__=='__main__':main()
