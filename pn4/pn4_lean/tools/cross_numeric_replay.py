"""Prepare and compile the closed arithmetic checker from its local Std sources.

Uses only source files in the project and the pinned Windows Lean toolchain.
The output is suitable as LEAN_PATH for cross_bank.py. Each source and object
is associated with its transitive input digests for resuming interrupted runs.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from cross_bank import digest
from measure import run


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('destination',type=Path)
    p.add_argument('--lean',type=Path,required=True)
    p.add_argument('--archive',type=Path,required=True)
    p.add_argument('--resume',action='store_true')
    p.add_argument('--prepare-only',action='store_true')
    p.add_argument('--with-model',action='store_true',help='also rebuild the direct cubic evaluator')
    a=p.parse_args()
    project=Path(__file__).resolve().parents[1]
    dest=a.destination.resolve()
    if not a.resume and dest.exists():
        p.error('select a new directory or resume the existing replay')
    if digest(a.archive)!='e33248ff2f133b1eefe4c3523bde6cd5e487a90741ad9257be2c0273f76e9b96':
        raise ValueError('Incorrect review archive')
    version=subprocess.check_output([str(a.lean),'--version'],encoding='utf8').strip()
    if ('4.37.0-rc1' not in version or 'x86_64-w64-windows-gnu' not in version
            or '0b77e12952ad39077d80d8bd6b66d601f225c321' not in version):
        raise ValueError(version)
    receipts=dest/'receipts'
    receipts.mkdir(parents=True,exist_ok=True)
    os.environ['LEAN_PATH']=str(dest)
    os.environ['LEAN_NUM_THREADS']='1'
    built={}
    def visit(name):
        if name in built:
            return built[name]
        rel=Path(*name.split('.')).with_suffix('.lean')
        src=(project/rel).read_bytes()
        deps=re.findall(r'(?m)^(?:public )?import ([\w.]+)\s*$',src.decode('utf-8-sig'))
        if any(d not in ('Std','Init','Lean') and not d.startswith('PN4.') for d in deps):
            raise ValueError('Unexpected non-local dependency '+name)
        dep_sig=[(d,visit(d)) for d in deps if d.startswith('PN4.')]
        file=dest/rel
        obj=file.with_suffix('.olean')
        file.parent.mkdir(parents=True,exist_ok=True)
        if file.exists() and file.read_bytes()!=src:
            raise ValueError('Frozen source has changed: '+str(file))
        if not file.exists():
            file.write_bytes(src)
        inputs=dict(version=version,source=sha256(src).hexdigest(),imports=dep_sig)
        signature=sha256(json.dumps(inputs,sort_keys=True).encode()).hexdigest()
        built[name]=signature
        if a.prepare_only:
            return signature
        ok=receipts/(name+'.ok.json')
        if ok.exists() and obj.exists():
            prior=json.loads(ok.read_text(encoding='utf8'))
            if prior['inputs']==signature and prior['olean']==digest(obj):
                return signature
        cmd=[str(a.lean),'-j','1','--root='+str(dest),'-o',str(obj),str(file)]
        if run(receipts/(name+'.json'),cmd):
            raise RuntimeError(name)
        ok.write_text(json.dumps(dict(inputs=signature,olean=digest(obj),**inputs),indent=2),encoding='utf8')
        return signature
    visit('PN4.CrossWeightCore')
    if a.with_model:
        visit('PN4.CrossLeafComputed')
        visit('PN4.CrossFrameWords')
        from cross_log_model import constants, lean_source
        if (dest/'PN4/CrossLogModel.lean').read_text(encoding='utf-8-sig')!=lean_source(*constants()):
            raise ValueError('Direct model coefficients differ from the regenerated polynomials')
    # The arithmetic coefficients and the 30 original measurement rows are regenerated independently.
    from weight_circuit import program
    lines=(dest/'PN4/CrossCubic.lean').read_text(encoding='utf8')
    if '  '+',\n  '.join(program())+']' not in lines:
        raise ValueError('The checked-in circuit differs from the generator')
    samples=receipts/'samples.lean'
    subprocess.run([os.sys.executable,str(project/'tools/cert_samples.py'),str(a.archive),'--out',str(samples)],check=True)
    if digest(samples)!=digest(dest/'PN4/CertificateSamples.lean'):
        raise ValueError('Original sample regeneration differs')
    (receipts/'inputs.json').write_text(json.dumps(dict(lean=version,modules=built,
        arithmetic_checked=not a.prepare_only),indent=2),encoding='utf8')
    print(f'{len(built)} local arithmetic sources in {dest}',flush=True)


if __name__=='__main__':
    main()
