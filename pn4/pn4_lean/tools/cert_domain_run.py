"""Replay generated data modules using native Windows Lean, with per-module receipts.
The caller supplies the freshly compiled PN4.CertificateDomainInt through LEAN_PATH.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
import ctypes
from ctypes import wintypes
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from cert_measure import ProcessMemoryCounters


DOMAIN_LEAVES=1131134
BATCH_SIZE=2048
BATCHES=(DOMAIN_LEAVES+BATCH_SIZE-1)//BATCH_SIZE
PINNED_LEAN='Lean (version 4.37.0-rc1, x86_64-w64-windows-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release)'


def file_digest(path):
    digest=sha256()
    with path.open('rb') as stream:
        for data in iter(lambda:stream.read(1024*1024),b''):
            digest.update(data)
    return digest.hexdigest()


def audit_existing(directory, kernel_hash, first, count):
    if not 0<=first<BATCHES or not 0<count<=BATCHES-first:
        raise ValueError(f'Expected a nonempty domain module range within [0, {BATCHES})')
    kernel=directory/'PN4/CertificateDomainInt.lean'
    if file_digest(kernel)!=kernel_hash:
        raise ValueError(f'Changed frozen integer checker source: {kernel}')
    kernel_obj=kernel.with_suffix('.olean')
    checker_object=file_digest(kernel_obj)
    if first==0 and count==BATCHES:
        extra={p.stem for p in directory.glob('DomainBlock*.lean')}-{f'DomainBlock{i:05d}' for i in range(BATCHES)}
        if extra:
            raise ValueError('Unexpected domain modules: '+', '.join(sorted(extra)[:3]))
    leaves=0
    for i in range(first,first+count):
        name=f'DomainBlock{i:05d}'
        begin=i*BATCH_SIZE
        expected=min(BATCH_SIZE,DOMAIN_LEAVES-begin)
        receipt=directory/'receipts'/(name+'.json')
        src=directory/(name+'.lean')
        obj=directory/(name+'.olean')
        for path in (receipt,src,obj):
            if not path.is_file():
                raise FileNotFoundError(f'{name} (domain ordinal {begin}): missing {path}')
        rec=json.loads(receipt.read_text(encoding='utf8'))
        data=src.read_bytes()
        fields={'module':name,'version':PINNED_LEAN,'return_code':0,'checker':kernel_hash,
                'source':sha256(data).hexdigest(),'olean':file_digest(obj)}
        if 'checker_olean' in rec:
            fields['checker_olean']=checker_object
        for field,value in fields.items():
            if rec.get(field)!=value:
                raise ValueError(f'{name} (domain ordinal {begin}): changed receipt field {field}')
        if data.count(b'0x')!=expected:
            raise ValueError(f'{name} (domain ordinal {begin}): expected {expected} encoded leaves')
        report=re.fullmatch(r"'PN4\.Certificate\.Domain\."+name+r"\.all_ok' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                            rec.get('output','').strip())
        if report is None or any(a.strip() not in {'propext','Classical.choice','Quot.sound'}
                for a in (report.group(1) or '').split(',') if a.strip()):
            raise ValueError(f'{name}: invalid all_ok axiom report')
        leaves+=expected
    print(f'Verified domain modules [{first}, {first+count}) and {leaves} original records.')


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('lean',type=Path);parser.add_argument('directory',type=Path)
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--first',type=int,default=0)
    parser.add_argument('--count',type=int)
    parser.add_argument('--verify-only',action='store_true',
        help='read receipts and original block sources/objects without launching Lean or writing outputs')
    a=parser.parse_args()
    directory=a.directory.resolve(); receipts=directory/'receipts'
    kernel_hash=file_digest(Path(__file__).resolve().parents[1]/'PN4/CertificateDomainInt.lean')
    if a.verify_only:
        audit_existing(directory,kernel_hash,a.first,BATCHES-a.first if a.count is None else a.count)
        return
    receipts.mkdir(exist_ok=True)
    checker_object=file_digest(directory/'PN4/CertificateDomainInt.olean')
    version=subprocess.check_output([str(a.lean),'--version']).decode().strip()
    paths=sorted(directory.glob('DomainBlock*.lean'))
    if a.jobs < 1 or not 0 <= a.first < len(paths) or (a.count is not None and not 0 < a.count <= len(paths)-a.first):
        parser.error('Invalid worker count or domain batch range')
    paths=paths[a.first:None if a.count is None else a.first+a.count]
    def verify(path):
        name=path.stem
        receipt=receipts/(name+'.json')
        obj=directory/(name+'.olean')
        digest=sha256(path.read_bytes()).hexdigest()
        if receipt.exists() and obj.exists():
            old=json.loads(receipt.read_text(encoding='utf8'))
            if old.get('module')==name and old.get('source')==digest and old.get('return_code')==0 and old.get('checker')==kernel_hash and old.get('checker_olean',checker_object)==checker_object and old.get('version')==version and old.get('olean')==file_digest(obj):
                return old
        begin=time.perf_counter()
        proc=subprocess.Popen([str(a.lean),'-j','1','--root='+str(directory),'-o',str(obj),str(path)],
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        output=proc.communicate()[0].decode('utf8',errors='replace')
        elapsed=time.perf_counter()-begin
        stats=ProcessMemoryCounters();stats.cb=ctypes.sizeof(stats)
        ok=ctypes.windll.psapi.GetProcessMemoryInfo(wintypes.HANDLE(int(proc._handle)),ctypes.byref(stats),stats.cb)
        if not ok: raise ctypes.WinError()
        result=dict(module=name,source=digest,checker=kernel_hash,checker_olean=checker_object,version=version,
                    return_code=proc.returncode,elapsed_sec=elapsed,peak_working_set_bytes=stats.PeakWorkingSetSize,output=output)
        if proc.returncode==0:
            result['olean']=sha256(obj.read_bytes()).hexdigest()
        receipt.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
        if proc.returncode: raise RuntimeError(name+' failed: '+output[-3000:])
        return result
    begin=time.perf_counter()
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        for i,result in enumerate(pool.map(verify,paths),1):
            if i in (1,5) or i%32==0:
                print(f'{i}/{len(paths)} verified in {time.perf_counter()-begin:.1f}s',flush=True)
    print(f'{len(paths)} modules verified.',flush=True)


if __name__=='__main__':
    main()
