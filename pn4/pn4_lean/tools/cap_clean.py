"""Build the finite cap or logarithm-table blocks with native Lean and Std, in a fresh directory."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
from time import perf_counter
from measure import run

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('fresh',type=Path)
    p.add_argument('--lean',type=Path,required=True)
    p.add_argument('--jobs',type=int,default=3)
    p.add_argument('--kind',choices=('cap','log'),default='cap')
    p.add_argument('--resume',action='store_true',help='Resume an interrupted run with the same sources and toolchain.')
    a=p.parse_args()
    root=Path(__file__).resolve().parents[1]
    fresh=Path(os.path.abspath(a.fresh))
    if not a.resume:
        fresh.mkdir(parents=True,exist_ok=False)
        (fresh/'PN4').mkdir(); (fresh/'build/PN4').mkdir(parents=True); (fresh/'logs').mkdir()
    prefix='LocalCapData' if a.kind=='cap' else 'LogGridData'
    chunks=sorted((root/'PN4').glob(prefix+'[0-9][0-9][0-9].lean'))
    assert len(chunks)==(65 if a.kind=='cap' else 128)
    base=[root/'PN4/LocalPackedCore.lean',root/'PN4/LocalCapDataRows.lean'] if a.kind=='cap' else [root/'PN4/LogGridCore.lean']
    src=base+chunks
    manifest={f.name:sha256(f.read_bytes()).hexdigest() for f in src}
    if a.resume:
        existing=json.loads((fresh/'sources.sha256.json').read_text(encoding='utf8'))
        if existing!=manifest or (fresh/'lean-toolchain').read_bytes()!=(root/'lean-toolchain').read_bytes():
            raise ValueError('Resume needs the same frozen source and toolchain')
        for f in src:
            if sha256((fresh/'PN4'/f.name).read_bytes()).hexdigest()!=manifest[f.name]:
                raise ValueError('Source mismatch: '+f.name)
    else:
        for f in src: shutil.copyfile(f,fresh/'PN4'/f.name)
        shutil.copyfile(root/'lean-toolchain',fresh/'lean-toolchain')
        (fresh/'sources.sha256.json').write_text(json.dumps(manifest,indent=2),encoding='utf8')
    os.chdir(fresh)
    os.environ['LEAN_PATH']=str(fresh/'build')
    os.environ['LEAN_NUM_THREADS']='1'
    def build(f):
        name=f.stem
        command=[str(a.lean),'-o','build/PN4/'+name+'.olean','PN4/'+f.name]
        report=fresh/'logs'/(name+'.json')
        output=fresh/'build/PN4'/(name+'.olean')
        if a.resume and output.is_file() and report.is_file():
            prev=json.loads(report.read_text(encoding='utf8'))
            # Older interrupted runs record a successful native Lean exit and its exact command.
            # New receipts additionally authenticate the output bytes on restart.
            digest=prev.get('output_sha256')
            old_command=prev.get('command',[])
            same_command=False
            if old_command and old_command[1:]==command[1:]:
                try:
                    same_command=os.path.samefile(old_command[0],command[0])
                except OSError:
                    pass
            if (prev['exit_code']==0 and same_command and output.stat().st_size>0
                    and (digest is None or digest==sha256(output.read_bytes()).hexdigest())):
                return prev
        code=run(report,command)
        if code: raise RuntimeError('Failed '+name)
        record=json.loads(report.read_text(encoding='utf8'))
        record['output_sha256']=sha256(output.read_bytes()).hexdigest()
        report.write_text(json.dumps(record,indent=2),encoding='utf8')
        return record
    start=perf_counter()
    results=[build(f) for f in base]
    with ThreadPoolExecutor(max_workers=a.jobs) as ex:
        results+=list(ex.map(build,chunks))
    result={'clean_directory':str(fresh),'lean':subprocess.check_output([str(a.lean),'--version'],encoding='utf8').strip(),
       'resumed':a.resume,'modules':len(results),'checked_blocks':len(chunks),'workers':a.jobs,
       'elapsed_seconds':round(perf_counter()-start,3),'maximum_per_process_commit_bytes':max(r['peak_process_committed_bytes'] for r in results),
       'sources_sha256':manifest}
    (fresh/'receipt.json').write_text(json.dumps(result,indent=2),encoding='utf8')
    print(f'All {len(chunks)} {a.kind} blocks passed.')

if __name__=='__main__':
    main()



