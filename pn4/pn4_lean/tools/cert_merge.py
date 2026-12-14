"""Write Lean composition proofs for real parent subtrees or for all 256 prefixes.

The result imports independent leaf-subtree modules produced by cert_prooftree.py.
It composes BoxSafe along their actual ancestral split axes. A missing or differently
located subproof cannot be used by Lean. For --all the last module exports all three
original statements using PN4.safe_global, subject to every imported proof building.
"""
from argparse import ArgumentParser
from array import array
from bisect import bisect_left
import json
from pathlib import Path
from cert_prooftree import Archive, ROOT, half, pair_list


class BankArchive:
    """The join only uses split positions and their closed endpoint boxes."""
    def __init__(self, archive, max_leaves):
        from cert_bank_glue import Layout, load_tree
        self.layout = Layout(load_tree(archive))
        self.raw = self.layout.raw
        self.ends = self.layout.end
        self.starts = self.layout.roots
        self.chunk_starts = array('I', self.layout.cuts(max_leaves))

    def locate(self, offset):
        return None, self.layout.box(offset)


def generate(review, destination, offset, max_parts, emit_chunks, bank_chunks=False, group_size=1):
    destination.mkdir(exist_ok=True,parents=True)
    starts=review.chunk_starts if bank_chunks else array('I',(a for a,_,_ in review.chunks))
    order=[]
    def child_sum(box,tag,l,r):
        return f'(split_safe (b := {pair_list(box)}) (by decide +kernel) ({tag}:Fin 8) {l} {r})'
    def chunk_count(pos):
        return bisect_left(starts,review.ends[pos])-bisect_left(starts,pos)
    def make(anchor, box, prefix=0, block=0, final=False):
        name='MergedAll' if final else (f'MergePrefix{prefix}_{block}' if prefix else f'Merge{anchor}')
        imports=[]
        def descend(pos,b,left_prefix,idx,entry):
            if left_prefix:
                tag=max(range(8),key=lambda j:b[j][1]-b[j][0])
                children=[]
                for r in (False,True):
                    j=2*idx+int(r)
                    cb=half(b,tag,r)
                    st=review.starts[j] if left_prefix==1 else pos
                    children.append(descend(st,cb,left_prefix-1,j,False))
                return child_sum(b,tag,*children)
            n=bisect_left(starts,pos)
            if n<len(starts) and starts[n]==pos:
                dep=f'Chunk{n:06d}'
                if bank_chunks:
                    dep=f'BankGroup{n//group_size:06d}' if group_size>1 else f'BankChunk{n:06d}'
                if emit_chunks:
                    review.module(n,destination/(dep+'.lean'))
                order.append(dep);imports.append(dep)
                return f'PN4.BankArchive.Chunk{n}.safe' if bank_chunks else f'PN4.Archive.Chunk{n}.safe'
            count=chunk_count(pos)
            if not count:
                raise ValueError(f'offset {pos} lies inside an existing certificate chunk')
            if not entry and (count>max_parts or (prefix>0 and not left_prefix)):
                dep=make(pos,b);imports.append(dep)
                return 'PN4.Archive.'+dep+'.safe'
            axis=review.raw[pos]
            assert axis<8
            return child_sum(b,axis,descend(pos+1,half(b,axis,False),0,0,False),
                        descend(review.ends[pos+1],half(b,axis,True),0,0,False))
        proof=descend(anchor,box,prefix,block,True)
        lines=['import PN4.Global']+(['import PN4.Rank'] if final else [])+['import '+s for s in dict.fromkeys(imports)]+['namespace PN4.Archive.'+name,
               'open Certificate','attribute [local irreducible] BoxSafe',
               'set_option maxHeartbeats 0','set_option maxRecDepth 100000',
               'def input : Box := '+pair_list(box),'theorem safe : BoxSafe input := '+proof,'#print axioms safe']
        if final:
            lines += ['theorem original : GlobalBound ∧ EqualityClassification ∧ EqualityCount := safe_global safe',
                      'theorem global_bound (ρ : Mat) (hρ : IsDensity ρ) : V5 ≤ S ρ := original.1 ρ hρ',
                      'theorem equality_iff (ρ : Mat) (hρ : IsDensity ρ) :',
                      '    S ρ = V5 ↔ ρ ∈ family := original.2.1 ρ hρ',
                      'theorem equality_count : Set.ncard {ρ : Mat | IsDensity ρ ∧ S ρ = V5} = 300 := original.2.2',
                      'theorem rank_two_strict (ρ : Mat) (hρ : IsDensity ρ) (hr : 2 ≤ ρ.rank) :',
                      '    V5 < S ρ := strict_of_rank_ge_two original.1 hρ hr',
                      '#check global_bound','#check equality_iff','#check equality_count','#check rank_two_strict',
                      '#check PN4.reference_attains','#print axioms original','#print axioms global_bound',
                      '#print axioms equality_iff','#print axioms equality_count','#print axioms rank_two_strict',
                      '#print axioms PN4.reference_attains']
        lines+=['end PN4.Archive.'+name]
        (destination/(name+'.lean')).write_bytes(('\n'.join(lines)+'\n').encode('utf8'))
        order.append(name)
        return name
    if offset is None:
        root=make(0,ROOT,8,0,True)
    else:
        _,box=review.locate(offset)
        root=make(offset,box)
    order=list(dict.fromkeys(order))
    (destination/(root+'-order.json')).write_text(json.dumps(order,indent=2)+'\n',encoding='utf8')
    return root,order


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('archive',type=Path);p.add_argument('--out',type=Path,required=True)
    scope=p.add_mutually_exclusive_group(required=True)
    scope.add_argument('--all',action='store_true');scope.add_argument('--offset',type=int)
    p.add_argument('--max-leaves',type=int,default=64);p.add_argument('--max-parts',type=int,default=256)
    p.add_argument('--emit-chunks',action='store_true')
    p.add_argument('--bank-chunks', action='store_true', help='import BankChunk modules generated by cert_bank_glue.py')
    p.add_argument('--group-size',type=int,default=1,help='matching number of bank subtrees per compiled module')
    a=p.parse_args()
    if a.bank_chunks and a.emit_chunks: p.error('generate bank chunks with cert_bank_glue.py')
    if not a.bank_chunks and a.group_size!=1: p.error('--group-size requires --bank-chunks')
    if min(a.max_leaves,a.max_parts,a.group_size)<1: p.error('positive chunk and merge sizes are required')
    reader=BankArchive if a.bank_chunks else Archive
    out,order=generate(reader(a.archive,a.max_leaves),a.out,a.offset,a.max_parts,a.emit_chunks,a.bank_chunks,a.group_size)
    print(f'{out}: {len(order)} modules in dependency order.')
