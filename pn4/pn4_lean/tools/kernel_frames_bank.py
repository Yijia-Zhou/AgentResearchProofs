"""Check up to four independent numeric modules in a single stock-kernel executable."""
from hashlib import sha256
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from cert_compile import check_axioms
from measure import run


BACKEND = 'kernel-frames-v1'
DRIVER_DIR = Path(__file__).resolve().parent/'kernel_frames'


def driver_inputs():
    return {name: sha256((DRIVER_DIR/name).read_bytes()).hexdigest()
            for name in ('KernelFrames.lean','lakefile.toml','lean-toolchain')}


def write_receipt(path, record):
    temp=path.with_suffix('.partial')
    temp.write_text(json.dumps(record,indent=2),encoding='utf8')
    temp.replace(path)


def verify_extra(old, out, name, words, digest, inputs):
    if 'backend' not in old:
        return True
    packed=out/(name+'.words')
    # The executable need not exist on a verification-only machine. The numerical
    # declarations can also be rechecked from their ordinary sources or .olean files.
    return (old['backend']==BACKEND and packed.is_file() and
            old.get('words')==sha256(words).hexdigest()==digest(packed) and
            old.get('driverSources')==inputs and len(old.get('driverExecutable',''))==64 and
            old.get('audit')==digest(out/(name+'.log')))


def check_group(group, out, lean, driver, driver_hash, inputs, limit, signature, version, digest):
    """Each tuple is (module name, first strict ordinal, count, ordinary Lean source, compact words)."""
    names=[row[0] for row in group]
    reports=out/'kernel-batches'
    reports.mkdir(exist_ok=True)
    key=names[0]+'-'+names[-1]
    env_path=os.environ.get('LEAN_PATH','')
    with TemporaryDirectory(prefix='.kernel-',dir=out) as tmp:
        stage=Path(tmp)
        rc=run(reports/(key+'.json'),[str(driver),str(out),str(stage),*names],limit)
        if rc:
            text=(reports/(key+'.log')).read_text(encoding='utf8',errors='replace').lower()
            alloc=('cannot allocate' in text or 'out of memory' in text or 'bad_alloc' in text or
                   rc & 0xffffffff in {0xc0000017,0xc000012d})
            if alloc and len(group)>1:
                half=len(group)//2
                for part in (group[:half],group[half:]):
                    check_group(part,out,lean,driver,driver_hash,inputs,limit,signature,version,digest)
                return
            raise RuntimeError(f'{key} native kernel exit code {rc}; see {reports}')

        tests=['import '+name for name in names]
        counts=[]
        for _,_,_,_,words in group:
            constants=[]
            for line in words.decode('ascii').splitlines():
                ns, lanes, _ = line.split(' ',2)
                tests.append(f'example : PN4.CrossLeaf.Full.checkModel {lanes} {ns}.mids {ns}.widths {ns}.radius = true := {ns}.numeric')
                constants.append(ns+'.numeric')
            tests.extend('#print axioms '+decl for decl in constants)
            counts.append(len(constants))
        audit=('\n'.join(tests)+'\n').encode('utf8')
        file=stage/'KernelBatchAudit.lean'
        file.write_bytes(audit)
        try:
            os.environ['LEAN_PATH']=str(stage)+os.pathsep+env_path
            rc=run(reports/(key+'-audit.json'),[str(lean),'-j1','--root='+str(stage),str(file)],limit)
        finally:
            os.environ['LEAN_PATH']=env_path
        if rc:
            raise RuntimeError(f'{key} standard Lean import audit failed')
        log=reports/(key+'-audit.log')
        check_axioms(audit,log)
        lines=[x for x in log.read_text(encoding='utf8').splitlines() if x.startswith("'")]
        if len(lines)!=sum(counts):
            raise ValueError(f'{key} has incomplete axiom reports')
        off=0
        for (name,first,n,src,words),count in zip(group,counts):
            side=stage/(name+'.log')
            side.write_text('\n'.join(lines[off:off+count])+'\n',encoding='utf8')
            check_axioms(src,side)
            off+=count
        # Only successfully checked outputs can replace old objects or receipts.
        for name,first,n,src,words in group:
            obj,log=out/(name+'.olean'),out/(name+'.log')
            (stage/obj.name).replace(obj)
            (stage/log.name).replace(log)
            write_receipt(out/(name+'.ok.json'),dict(first=first,count=n,source=sha256(src).hexdigest(),
                olean=digest(obj),imports=signature,version=version,backend=BACKEND,
                words=sha256(words).hexdigest(),driverSources=inputs,driverExecutable=driver_hash,
                audit=digest(log)))
            print(f'{name} ({n})',flush=True)
