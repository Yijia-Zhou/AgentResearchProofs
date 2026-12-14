"""Small, independent arithmetic comparison of the StrictWide prototype and the scalar strict check."""
import re
from random import Random

from strict_wide_constants import rows, pack, ROOT

B = 1 << 64
MASK = B-1
R = pack([1]*8)
AB = 1 << 50
DB = 1 << 62
J,A,T,K = 1<<14,1<<30,1<<25,1<<18

def trunc(x,d):
    return -((-x)//d) if x<0 else x//d

def quo(p):
    low = ((1<<30)-1)*R
    return (((p>>30)&(((1<<34)-1)*R))+
            ((R-((p>>62)&R)) & ((((p&low)+low)>>30)&R)))

def load_table():
    words = []
    for i in range(128):
        data=(ROOT/'PN4'/f'LogGridData{i:03}.lean').read_text(encoding='utf8')
        words.extend(map(lambda s:int(s,16), re.findall(r'0x[0-9a-fA-F]+', data)))
    assert len(words)==2048
    def lookup(ix):
        a,b=divmod(ix-1,128)
        return (words[a]>>(24*b))&((1<<24)-1)
    return lookup

def check(box,data,cols,dirs,lookup):
    m=[(l+h)//2 for l,h in box]
    h=[(u-l)//2 for l,u in box]
    n=J**2+sum(x*x for x in m)
    raw=AB*pack([1]*60)+sum(x*c for x,c in zip([J]+m,cols))
    assert raw>=0
    total=0
    reference=[0]*10
    for index,row in enumerate(data):
        true=[sum(x*y for x,y in zip([J]+m,channel)) for channel in zip(*row)]
        got=[((raw>>(128*index+64*i))&MASK)-AB for i in range(2)]
        assert true==got, (index,'amplitude')
        ar,ai=[trunc(a,1<<19) for a in got]
        s=(ar*ar+ai*ai)//T
        ix=min(K,max(1,((s+14)*8*K+n-1)//n))
        w=lookup(ix)
        p=DB*R+ar*dirs[index][0]+ai*dirs[index][1]
        q=quo(p)
        ref=[trunc(ar*x+ai*y,A) for x,y in row[1:]]
        assert all(((q>>(64*j))&MASK)-(1<<32)==v for j,v in enumerate(ref)),(index,'direction')
        total+=w*(q+(1<<512)+(s<<576))
        for j,v in enumerate(ref+[1,s]):
            reference[j]+=w*v
    sw=(total>>512)&MASK
    grad=[((total>>(64*j))&MASK)-sw*(1<<32) for j in range(8)]
    assert grad+[sw,total>>576]==reference

def main():
    rng=Random(20261204)
    data=rows()
    cols=[pack([v for row in data for v in row[j]]) for j in range(9)]
    dirs=[(pack(p[0] for p in row[1:]),pack(p[1] for p in row[1:])) for row in data]
    lookup=load_table()
    boxes=[]
    for key in re.findall(r'0x[0-9a-fA-F]+',(ROOT/'certificates'/'strict64-grid.lean').read_text(encoding='utf8')):
        k=int(key,16)
        boxes.append([(((k>>(32*j))&65535)-J, ((k>>(32*j+16))&65535)-J) for j in range(8)])
    num_real=len(boxes)
    for bits in range(256):
        boxes.append([((2*((bits>>j)&1)-1)*J,)*2 for j in range(8)])
    for _ in range(200):
        boxes.append([tuple(sorted([rng.randint(-J,J),rng.randint(-J,J)])) for _ in range(8)])
    for box in boxes:
        check(box,data,cols,dirs,lookup)
    signed=[-(1<<60),-(1<<30)-1,-(1<<30),-1,0,1,(1<<30)-1,1<<30]
    q=quo(DB*R+pack(signed))
    assert [((q>>(64*j))&MASK)-(1<<32) for j in range(8)]==[trunc(v,A) for v in signed]
    print(f'{num_real} actual leaf boxes, 256 chart corners, 200 random boxes and signed truncation edges matched exactly.')

if __name__=='__main__':
    main()

