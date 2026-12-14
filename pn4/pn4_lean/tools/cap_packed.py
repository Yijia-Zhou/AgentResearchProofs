from pathlib import Path
from argparse import ArgumentParser
from itertools import combinations
from cap_boxes import walk

def encode(at,num,box,u,h):
    assert 0<=u<2**24 and 0<=h<2**24
    p=num+(u<<8)+(h<<32)
    for j,(lo,hi) in enumerate(box):
        assert -32768<=lo<=hi<=32767
        p+=((lo+32768)+((hi+32768)<<16))<<(56+32*j)
    return p+(at<<312)

def generate(archive,out,count=None,block_size=1024):
    out.mkdir(exist_ok=True,parents=True)
    labels={}
    blocks=[]
    for at,num,label,row,box,u,h,_ in walk(archive):
        labels[num]=(label,row)
        blocks.append(encode(at,num,box,u,h))
        if count and len(blocks)>=count: break
    t=['import PN4.LocalPackedCore','namespace PN4.Local.CapBoxData','open PN4.Local.PackedCap',
       'set_option maxRecDepth 100000','set_option maxHeartbeats 0']
    def matchdef(name,codomain,values):
        t.append('def '+name+' : Nat → '+codomain)
        for n,v in values.items(): t.append(f'  | {n} => {v}')
        t.append(f'  | _ => {next(iter(values.values()))}')
    pairs=list(combinations(range(5),2))
    def vector(row):
        pairs=[f'({a},{b})' for a,b in row]
        return 'fun i => match i.val with '+' '.join(f'| {n} => {v}' for n,v in enumerate(pairs[:4]))+' | _ => '+pairs[4]
    matchdef('rows','Fin 5 → Int × Int',{n:vector(row) for n,(_,row) in labels.items()})
    (out/'LocalCapDataRows.lean').write_text('\n'.join(t+['end PN4.Local.CapBoxData'])+'\n',encoding='utf8')
    t=['import PN4.LocalPackedSpec','import PN4.LocalCapDataRows','namespace PN4.Local.CapBoxData',
       'open PN4.Local.CapBoxes','set_option maxRecDepth 100000','set_option maxHeartbeats 0']
    matchdef('labels','PN4.Equality.Label',{n:f'({b},{pairs.index((j,k))},{l})' for n,((b,j,k,l),_) in labels.items()})
    t+=['theorem bound_rows (i : Nat) : calibrated (labels i) (rows i) = true := by','  unfold labels rows',
        '  split <;> first | decide +kernel | (split <;> first | contradiction | decide +kernel)','end PN4.Local.CapBoxData']
    (out/'LocalCapDataCalibrated.lean').write_text('\n'.join(t)+'\n',encoding='utf8')
    for i,off in enumerate(range(0,len(blocks),block_size)):
        t=['import PN4.LocalCapDataRows','namespace PN4.Local.CapBoxData','open PN4.Local.PackedCap',
           'set_option maxRecDepth 100000','set_option maxHeartbeats 0',f'def block{i} : List Nat := [',
           ',\n'.join(f'0x{x:x}' for x in blocks[off:off+block_size])+']',
           f'theorem ok{i} : block{i}.all (check rows) = true := by decide +kernel',
           'end PN4.Local.CapBoxData']
        (out/f'LocalCapData{i:03}.lean').write_text('\n'.join(t)+'\n',encoding='utf8')
    ids=list(range((len(blocks)+block_size-1)//block_size))
    t=['import PN4.LocalCapDataCalibrated']+[f'import PN4.LocalCapData{i:03}' for i in ids]
    t+=['namespace PN4.Local.CapBoxData','open PN4.Certificate PN4.Local.CapBoxes',
        'set_option maxRecDepth 100000','set_option maxHeartbeats 0',
        '/-- Checked blocks in the original DFS cap order. -/',
        'def certified : Nat → {L : List Nat // L.all (PN4.Local.PackedCap.check rows) = true}']
    t+=[f'  | {i} => ⟨block{i},ok{i}⟩' for i in ids]
    t+=['  | _ => ⟨[],rfl⟩',f'def blocks (i : Fin {len(ids)}) := (certified i.val).val',
        f'theorem all_ok (b : Fin {len(ids)}) : (blocks b).all (PN4.Local.PackedCap.check rows) = true :=',
        '  (certified b.val).property',
        f'theorem count : (List.range {len(ids)}).foldl (fun n i => n+(certified i).val.length) 0 = {len(blocks)} := by decide +kernel',
        'theorem every_cap {b} {p : Nat} (hp : p ∈ blocks b) {x : Fin 8 → ℝ}',
        '    (hx : contains (List.ofFn (packedBox p)) x) :',
        '    0 ≤ 1-overlap (ray (labels (packedRow p))) x ∧ 1-overlap (ray (labels (packedRow p))) x ≤ 1/90 :=',
        '  verified_sound bound_rows (packed_eq rows p ▸ List.all_eq_true.mp (all_ok b) p hp) hx',
        '#print axioms count','#print axioms every_cap','end PN4.Local.CapBoxData']
    (out/'LocalCapData.lean').write_text('\n'.join(t)+'\n',encoding='utf8')

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('archive',type=Path); p.add_argument('out',type=Path)
    p.add_argument('--count',type=int); p.add_argument('--block-size',type=int,default=1024)
    a=p.parse_args()
    generate(a.archive,a.out,a.count,a.block_size)



