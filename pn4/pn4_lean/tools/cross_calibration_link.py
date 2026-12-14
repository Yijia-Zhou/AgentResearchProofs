"""Assemble contiguous, kernel-checked cubic weight segments."""
from argparse import ArgumentParser
import json
import os
from pathlib import Path
from cross_bank import digest
from cert_compile import check_axioms
from measure import run


def tree(proofs, join):
    if len(proofs)==1:
        return proofs[0]
    m=len(proofs)//2
    return '('+join+' '+tree(proofs[:m],join)+' '+tree(proofs[m:],join)+')'


def compile_module(lean,out,name,imports,lines,model):
    ns='PN4.CrossLeaf.'+('Full' if model else 'WordCode')
    src='\n'.join(['import PN4.'+('CrossModelCalibration' if model else 'CrossWeightSound'),
        *('import '+s for s in imports),'namespace '+ns,
        'set_option maxRecDepth 20000','set_option maxHeartbeats 0',
        *lines, 'end '+ns,''])
    file=out/(name+'.lean')
    file.write_bytes(src.encode('utf8'))
    cmd=[str(lean),'-j','1','--root='+str(out),'-o',str(out/(name+'.olean')),str(file)]
    if run(out/(name+'.json'),cmd):
        raise RuntimeError('Failed to check '+name)
    check_axioms(src.encode('utf8'),out/(name+'.log'))


def contiguous_blocks(out):
    pos=0
    blocks=[]
    for file in sorted(out.glob('CrossWeights*.ok.json')):
        name=file.name.split('.')[0]
        rec=json.loads(file.read_text(encoding='utf8'))
        start,count=rec['first'],rec['count']
        if name!=f'CrossWeights{start+1:06d}' or not 0<=start<262144 or not 1<=count<=262144-start:
            raise ValueError('Invalid calibration interval '+name)
        if start<pos:
            continue
        if start!=pos:
            raise ValueError(f'Calibration gap at {pos+1}, next block starts at {start+1}')
        if digest(out/(name+'.lean'))!=rec['source'] or digest(out/(name+'.olean'))!=rec['olean']:
            raise ValueError('Changed calibration source or object '+name)
        blocks.append((start+1,count,name))
        pos+=count
    return pos,blocks


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('out',type=Path)
    p.add_argument('--lean',required=True,type=Path)
    p.add_argument('--pilot',action='store_true',help='check only a contiguous leading prefix')
    p.add_argument('--model',action='store_true',help='link the direct model proof in dual-evaluator weight blocks')
    a=p.parse_args()
    out=a.out.resolve()
    os.environ['LEAN_PATH']+=os.pathsep+str(out)
    os.environ['LEAN_NUM_THREADS']='1'
    pos,blocks=contiguous_blocks(out)
    if not blocks or (not a.pilot and pos!=262144):
        raise ValueError(f'Checked only {pos}/262144 entries')
    groups=[]
    kind='ModelSegment' if a.model else 'Segment'
    join='join_model_segments' if a.model else 'joinSegment'
    kernel='model_kernelBlock' if a.model else 'kernelBlock'
    val='modelNumeric' if a.model else 'numeric'
    for off in range(0,len(blocks),16):
        subset=blocks[off:off+16]
        first=subset[0][0]
        size=sum(n for _,n,_ in subset)
        group=('CrossModelGroup' if a.model else 'CrossCalGroup')+f'{first:06d}N{size}'
        lines=[]
        ps=[]
        for start,n,name in subset:
            proof=f'b{start}'
            ps.append(proof)
            data='PN4.CrossLeaf.WordCode.'+name
            lines += [f'private theorem {proof} : {kind} {start} {n} :=',
                f'  {kernel} (first := {start}) (n := {n}) (by decide) {data}.inputs {data}.{val} {data}.valid']
        lines += [f'theorem {group} : {kind} {first} {size} := '+tree(ps,join)]
        compile_module(a.lean,out,group,[x[2] for x in subset],lines,a.model)
        groups.append(group)
    segment='cubicPrefix'+str(pos)
    lines=[f'theorem {segment} : {kind} 1 {pos} := '+tree(groups,join)]
    if pos==262144:
        lookup,assemble=('scalarModel','model_calibration') if a.model else ('weight','calibration_of_segment')
        lines+=['theorem calibrated {i : Nat} (lo : 1 ≤ i) (hi : i ≤ 262144) :',
            f'    Certificate.logCalibrated ⟨i,{lookup} i⟩ = true :=',
            f'  {assemble} {segment} lo hi','#print axioms calibrated']
    else:
        lines+=['#print axioms '+segment]
    name=('CrossModel' if a.model else 'CrossWeight')+('Table' if pos==262144 else f'Prefix{pos}')
    compile_module(a.lean,out,name,groups,lines,a.model)


if __name__=='__main__':
    main()
