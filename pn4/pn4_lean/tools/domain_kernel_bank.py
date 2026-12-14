"""Build the original DomainBlock modules using compact, stock-kernel-checked proof terms."""
from argparse import ArgumentParser
from hashlib import sha256
from functools import lru_cache
from itertools import islice
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from cert_compile import check_axioms
from cert_domain import records
from cert_domain_finish import group_source
from cert_domain_run import audit_existing, BATCHES, BATCH_SIZE, DOMAIN_LEAVES, PINNED_LEAN, file_digest
from kernel_frames_bank import write_receipt
from measure import run


ARCHIVE_HASH='e33248ff2f133b1eefe4c3523bde6cd5e487a90741ad9257be2c0273f76e9b96'
ROOT=Path(__file__).resolve().parent
DRIVER_V1=('DomainKernel.lean','lakefile.toml','lean-toolchain')
DRIVER_V2=(*DRIVER_V1,'DomainKernelJoin.lean')


def original_source(name, rows):
    ns='PN4.Certificate.Domain.'+name
    return ('\n'.join(['import PN4.CertificateDomainInt','namespace '+ns,
        'set_option maxRecDepth 100000','set_option maxHeartbeats 0','def records : List Nat := [',
        ',\n'.join(f'0x{x:x}' for x in rows)+']',
        'theorem all_ok : records.all PN4.DomainInt.verify = true := by decide +kernel',
        '#print axioms all_ok','end '+ns,''])).encode('utf8')


def kernel_sources():
    return {x:file_digest(ROOT/'kernel_domain'/x) for x in DRIVER_V2}


@lru_cache(maxsize=None)
def frozen_driver(directory, hashes, executable):
    """Validate an older receipt against its actual, archived compiler build."""
    key='-'.join(h[:12].upper() for _,h in hashes)
    frozen=directory.parent/'driver'/key
    binary=frozen/'.lake/build/bin/domain-kernel.exe'
    if (any(file_digest(frozen/f)!=h for f,h in hashes) or file_digest(binary)!=executable):
        raise ValueError(f'Frozen driver mismatch in {frozen}')


def join_helper(a, checker_hash, checker_obj, build):
    directory=a.directory
    name='DomainKernelJoin'
    file=directory/(name+'.lean')
    obj=file.with_suffix('.olean')
    receipt=directory/'receipts'/(name+'.json')
    log=directory/'receipts'/(name+'-compile.log')
    data=(ROOT/'kernel_domain'/(name+'.lean')).read_bytes()
    expected={'source':sha256(data).hexdigest(),'checker_source':checker_hash,'checker_olean':checker_obj,
              'version':PINNED_LEAN,'module':name}
    def verify():
        r=json.loads(receipt.read_text(encoding='utf8'))
        if (any(r.get(k)!=v for k,v in expected.items()) or file.read_bytes()!=data or
                r['olean']!=file_digest(obj) or r['audit']!=file_digest(log)):
            raise ValueError('Changed domain concatenation helper')
        check_axioms(data,log)
        return {'source':r['source'],'olean':r['olean'],'compile_receipt':file_digest(receipt),'audit':r['audit']}
    if file.is_file() and file.read_bytes()!=data:
        raise ValueError('Changed frozen source '+str(file))
    if receipt.is_file():
        try:
            return verify()
        except (ValueError,KeyError,FileNotFoundError):
            if not build:
                raise
    if not build:
        raise ValueError('Missing checked domain concatenation helper')
    file.write_bytes(data)
    with TemporaryDirectory(prefix='.domain-join-',dir=directory) as tmp:
        stage=Path(tmp)/obj.name
        rc=run(directory/'receipts'/(name+'-compile.json'),[str(a.lean),'-j1','--root='+str(directory),
               '-o',str(stage),str(file)],a.limit_mib)
        if rc:
            raise RuntimeError(name+' failed to compile')
        check_axioms(data,log)
        stage.replace(obj)
        write_receipt(receipt,{**expected,'olean':file_digest(obj),'audit':file_digest(log)})
    return verify()


def batch(a, group, checker_hash, checker_obj, source_hashes, exe_hash):
    directory=a.directory
    names=[x[0] for x in group]
    reports=directory/'kernel-batches'
    reports.mkdir(exist_ok=True)
    key='v2-'+names[0]+'-'+names[-1]
    with TemporaryDirectory(prefix='.domain-',dir=directory) as tmp:
        stage=Path(tmp)
        rc=run(reports/(key+'.json'),[str(a.driver),str(directory),str(stage),*names],a.limit_mib)
        if rc:
            msg=(reports/(key+'.log')).read_text(encoding='utf8',errors='replace').lower()
            if len(names)>1 and ('cannot allocate' in msg or 'out of memory' in msg or 'bad_alloc' in msg or
                                 (rc & 0xffffffff) in {0xc0000017,0xc000012d}):
                half=len(group)//2
                for part in (group[:half],group[half:]):
                    batch(a,part,checker_hash,checker_obj,source_hashes,exe_hash)
                return
            raise RuntimeError(f'{key}: native kernel rejected the module, exit {rc}')
        # Exercise the same downstream definition and list proofs as the final
        # group assembler, in addition to directly checking each block API.
        cert=[group_source(0,names,sum(x[2] for x in group)),'set_option maxRecDepth 100000']
        for name,_,count in group:
            ns='PN4.Certificate.Domain.'+name
            cert += [f'example : {ns}.records.length = {count} := by decide +kernel',
                     f'example : {ns}.records.all PN4.DomainInt.verify = true := {ns}.all_ok',
                     '#print axioms '+ns+'.all_ok']
        audit=('\n'.join(cert)+'\n').encode('utf8')
        file=stage/'DomainNativeAudit.lean'
        file.write_bytes(audit)
        try:
            os.environ['LEAN_PATH']=os.pathsep.join(map(str,[stage,directory]))
            rc=run(reports/(key+'-audit.json'),[str(a.lean),'-j1','--root='+str(stage),str(file)],a.limit_mib)
        finally:
            os.environ['LEAN_PATH']=str(directory)
        if rc:
            raise RuntimeError(key+': stock Lean import failed')
        log=reports/(key+'-audit.log')
        if 'PANIC' in log.read_text(encoding='utf8'):
            raise RuntimeError(key+': downstream compiler reported an internal panic')
        check_axioms(audit,log)
        outcomes=[s for s in log.read_text(encoding='utf8').splitlines() if s.startswith("'")]
        if len(outcomes)!=len(group):
            raise ValueError(key+': invalid audit output')
        for (name,src_digest,count),outcome in zip(group,outcomes):
            obj=directory/(name+'.olean')
            (stage/obj.name).replace(obj)
            write_receipt(directory/'receipts'/(name+'.json'),dict(module=name,source=src_digest,
                checker=checker_hash,checker_olean=checker_obj,version=PINNED_LEAN,return_code=0,
                output=outcome+'\n',olean=file_digest(obj),archive=ARCHIVE_HASH,record_count=count,
                backend='domain-kernel-v2',driver_sources=source_hashes,driver_executable=exe_hash,
                join_helper=a.join_receipt,chunk_size=128,
                kernel_batch=key,import_audit=file_digest(log)))
            print(f'{name} ({count})',flush=True)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('lean',type=Path)
    p.add_argument('directory',type=Path)
    p.add_argument('--archive',type=Path,required=True)
    p.add_argument('--driver',type=Path)
    p.add_argument('--branches',type=int,choices=(1,2,3,4),default=2)
    p.add_argument('--first',type=int,default=0)
    p.add_argument('--count',type=int)
    p.add_argument('--limit-mib',type=int,default=3072)
    p.add_argument('--verify-only',action='store_true')
    p.add_argument('--recheck',action='store_true',help='add a separate stock leanchecker pass to the selected modules')
    a=p.parse_args()
    count=BATCHES-a.first if a.count is None else a.count
    if not 0<=a.first<BATCHES or not 1<=count<=BATCHES-a.first:
        p.error('invalid module range')
    if not a.verify_only and not a.driver:
        p.error('--driver is required to build modules')
    if a.verify_only and a.recheck:
        p.error('--verify-only does not launch kernel processes')
    directory=a.directory=a.directory.resolve()
    a.lean=a.lean.resolve()
    checker=ROOT.parent/'PN4/CertificateDomainInt.lean'
    checker_hash=file_digest(checker)
    checker_obj=file_digest(directory/'PN4/CertificateDomainInt.olean')
    if file_digest(directory/'PN4/CertificateDomainInt.lean')!=checker_hash or file_digest(a.archive)!=ARCHIVE_HASH:
        raise ValueError('Unexpected domain checker or review archive')
    driver_files=kernel_sources()
    a.join_receipt=None
    if not a.verify_only:
        a.driver=a.driver.resolve()
        exe_hash=file_digest(a.driver)
        driver_root=a.driver.parents[3]
        if any(file_digest(driver_root/name)!=h for name,h in driver_files.items()):
            raise ValueError('Native domain driver sources do not match the frozen replay package')
        if subprocess.check_output([str(a.lean),'--version'],encoding='utf8').strip()!=PINNED_LEAN:
            raise ValueError('Wrong Lean toolchain')
        os.environ['LEAN_SYSROOT']=str(a.lean.parents[1])
        os.environ['PATH']=str(a.lean.parent)+os.pathsep+os.environ.get('PATH','')
        os.environ['LEAN_PATH']=str(directory)
        os.environ['LEAN_NUM_THREADS']=str(a.branches)
        (directory/'receipts').mkdir(exist_ok=True)
        a.join_receipt=join_helper(a,checker_hash,checker_obj,True)
    stream=islice(records(a.archive),a.first*BATCH_SIZE,None)
    group=[]
    names=[]
    for i in range(a.first,a.first+count):
        name=f'DomainBlock{i:05d}'
        names.append(name)
        expected=min(BATCH_SIZE,DOMAIN_LEAVES-i*BATCH_SIZE)
        rows=list(islice(stream,expected))
        if len(rows)!=expected:
            raise ValueError('Incomplete review tree at '+name)
        src=original_source(name,rows)
        digest=sha256(src).hexdigest()
        file=directory/(name+'.lean')
        if file.exists():
            if file.read_bytes()!=src:
                raise ValueError(f'{name} differs from the pinned review tree')
        elif a.verify_only:
            raise FileNotFoundError(file)
        else:
            file.write_bytes(src)
        receipt=directory/'receipts'/(name+'.json')
        if receipt.is_file() and (directory/(name+'.olean')).is_file():
            try:
                audit_existing(directory,checker_hash,i,1)
                r=json.loads(receipt.read_text(encoding='utf8'))
                backend=r.get('backend')
                if backend is not None:
                    if backend not in ('domain-kernel-v1','domain-kernel-v2'):
                        raise ValueError(name+': unknown domain kernel backend')
                    log=directory/'kernel-batches'/(r['kernel_batch']+'-audit.log')
                    if (r['archive']!=ARCHIVE_HASH or r['record_count']!=expected or
                            r['import_audit']!=file_digest(log)):
                        raise ValueError(name+': changed kernel provenance')
                    files=DRIVER_V1 if backend=='domain-kernel-v1' else DRIVER_V2
                    old=r['driver_sources']
                    if set(old)!=set(files):
                        raise ValueError(name+': incomplete driver source list')
                    if backend=='domain-kernel-v1' or old!=driver_files:
                        frozen_driver(directory,tuple((f,old[f]) for f in files),r['driver_executable'])
                    elif not a.verify_only and r['driver_executable']!=exe_hash:
                        frozen_driver(directory,tuple((f,old[f]) for f in files),r['driver_executable'])
                    if backend=='domain-kernel-v2':
                        if a.join_receipt is None:
                            a.join_receipt=join_helper(a,checker_hash,checker_obj,False)
                        if r['join_helper']!=a.join_receipt or r['chunk_size']!=128:
                            raise ValueError(name+': changed domain concatenation helper')
                continue
            except (KeyError,ValueError,FileNotFoundError):
                if a.verify_only:
                    raise
        if a.verify_only:
            raise ValueError('Missing or changed checked output '+name)
        group.append((name,digest,expected))
        if len(group)==a.branches:
            batch(a,group,checker_hash,checker_obj,driver_files,exe_hash)
            group=[]
    if group:
        batch(a,group,checker_hash,checker_obj,driver_files,exe_hash)
    if a.first+count==BATCHES and next(stream,None) is not None:
        raise ValueError('Unexpected extra review records')
    if a.first==0 and count==BATCHES:
        extra={f.stem for f in directory.glob('DomainBlock*.lean')}-set(names)
        if extra:
            raise ValueError('Unexpected archived module '+sorted(extra)[0])
    if a.recheck:
        out=directory/'kernel-batches'
        out.mkdir(exist_ok=True)
        targets=['DomainKernelJoin',*names]
        for j in range(0,len(targets),a.branches):
            modules=targets[j:j+a.branches]
            report=out/('recheck-'+modules[0]+'-'+modules[-1]+'.json')
            rc=run(report,[str(a.lean.with_name('leanchecker.exe')),'--verbose',*modules],a.limit_mib)
            if rc:
                raise RuntimeError('Stock leanchecker failed on '+modules[0])
            logs=report.with_suffix('.log').read_text(encoding='utf8').splitlines()
            if any('replaying '+name not in logs for name in modules):
                raise ValueError('Incomplete stock leanchecker report')
    print(f'{count} domain modules aligned to original tree, beginning at domain ordinal {a.first*BATCH_SIZE}.')


if __name__=='__main__':
    main()
