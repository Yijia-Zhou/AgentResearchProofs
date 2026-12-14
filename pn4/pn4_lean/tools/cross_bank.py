"""Build strict leaf frames or cubic calibration blocks from explicit integers.

A successful numeric receipt certifies only the stated Boolean check. The
semantic bridge and the tree frontier assembly consume it in separate modules.
"""
import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal
from hashlib import sha256
import json
from math import isqrt
import os
from pathlib import Path
import struct
import subprocess
from cross_log_model import constants, model
from cert_compile import check_axioms
import kernel_frames_bank as kernel_bank
from measure import run


RECORD = struct.Struct('<I16H')
STRICT_COUNT = 5387228
INDEX_SHA = 'f8b141dd6e6699bacb73a842d9cdb37e21a3748a600b27ae92be6817140b7776'
HEADER = 'set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'


def word(values):
    return hex(int.from_bytes(b''.join(x.to_bytes(16,'little') for x in values),'little'))


def strict(data, first, fast=False, dense=False, word_records=None):
    mid, half = [[] for _ in range(8)], [[] for _ in range(8)]
    radii = []
    for off,*ends in RECORD.iter_unpack(data):
        ss = 0
        for a in range(8):
            lo,hi = ends[2*a:2*a+2]
            if not 0 <= lo <= hi <= 32768 or (hi-lo)%2:
                raise ValueError((off,a,lo,hi))
            h = (hi-lo)//2
            mid[a].append((lo+hi)//2)
            half[a].append(h)
            ss += h*h
        r = isqrt(ss)
        radii.append(r+int(r*r < ss))
    n = len(radii)
    name = f'CrossStrict{first:07d}'
    ns = 'PN4.CrossLeaf.Archive.'+name
    module, check = ('CrossLeafComputed','Full.checkModel') if fast else ('CrossCubic','WordCode.check')
    imports=f'import PN4.{module}\n'+('import PN4.CrossFrameWords\n' if dense else '')
    source = imports+f'namespace {ns}\n'+HEADER
    compact=[]
    def field(values):
        if not dense:
            return word(values)
        packed=int.from_bytes(b''.join(x.to_bytes(2,'little') for x in values),'little')
        if word_records is not None:
            # Decimal preserves support for long frames on Python builds with a
            # limit on str(bigint). All values come from 16-bit coordinates.
            compact.append(str(packed) if packed.bit_length()<12000 else format(Decimal(packed),'f'))
        return f'FrameWords.expand16 {(n-1).bit_length()} 0x{packed:x}'
    for var,cols in [('mids',mid),('widths',half)]:
        source += f'def {var} : List Nat := [\n'+',\n'.join(map(field,cols))+']\n'
    source += f'def radius : Nat := {field(radii)}\n'
    if word_records is not None:
        if len(compact)!=17:
            raise ValueError('Compact kernel frame requires dense coordinates')
        word_records.append(' '.join([ns,str(n),str((n-1).bit_length()),*compact]))
    source += f'theorem numeric : {check} {n} mids widths radius = true := by decide +kernel\n'
    return name, source + f'#print axioms numeric\nend {ns}\n'


def calibration(first, n, coeff, fast=False):
    name = f'CrossWeights{first:06d}'
    ns = 'PN4.CrossLeaf.WordCode.'+name
    x = word(range(first,first+n))
    y = word(model(i,*coeff) for i in range(first,first+n))
    source = 'import PN4.CrossWeightCore\n'+('import PN4.CrossLeafComputed\n' if fast else '')+f'namespace {ns}\n'+HEADER
    source += f'def input : Nat := {x}\ndef output : Nat := {y}\n'
    source += f'theorem inputs : consecutive {n} {first} input = true := by decide +kernel\n'
    source += f'theorem numeric : weightWord (Full.ops {n}) input = output := by decide +kernel\n'
    if fast:
        source += f'theorem modelNumeric : Full.modelWeight (Full.ops {n}) input = output := by decide +kernel\n#print axioms modelNumeric\n'
    source += f'theorem valid : calibratedWord {n} {first} output = true := by decide +kernel\n'
    return name,source+f'#print axioms numeric\n#print axioms valid\nend {ns}\n'


def digest(path):
    with path.open('rb') as f:
        h = sha256()
        for b in iter(lambda:f.read(1024*1024),b''):
            h.update(b)
    return h.hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('kind',choices=['strict','weights'])
    p.add_argument('out',type=Path)
    p.add_argument('--index',type=Path)
    p.add_argument('--size',type=int,default=512)
    p.add_argument('--group-size',type=int,default=1,help='strict frames per generated Lean module')
    p.add_argument('--start',type=int,default=0,help='zero-based ordinal')
    p.add_argument('--count',type=int,help='number of blocks')
    p.add_argument('--lean',type=Path,help='kernel-check the emitted modules using the active LEAN_PATH')
    p.add_argument('--verify-only',action='store_true',
        help='verify frozen numerical inputs, existing sources, objects and logged axiom reports without launching Lean or writing files')
    p.add_argument('--model',action='store_true',help='use the direct cubic evaluator for strict frames, or verify it alongside WordCode in each weight block')
    p.add_argument('--limit-mib',type=int,help='optional Windows job commit limit per native checker')
    p.add_argument('--threads',type=int,choices=(1,2,4),default=1,help='worker threads inside one Lean process')
    p.add_argument('--workers',type=int,choices=(1,2),default=1,help='independent native checkers for strict frames')
    p.add_argument('--kernel-driver',type=Path,help='checked-term executable built in tools/kernel_frames; requires --lean for an ordinary import audit')
    p.add_argument('--branches',type=int,choices=(1,2,3,4),default=4,help='independent kernel modules in one --kernel-driver process')
    p.add_argument('--dense',action='store_true',help='store each 16-bit strict coordinate densely and expand it in Lean')
    a=p.parse_args()
    total = STRICT_COUNT if a.kind=='strict' else 262144
    if not (a.size>0 and 0<=a.start<total and (a.count is None or a.count>0)):
        p.error('invalid block range')
    if a.group_size<1 or (a.group_size>1 and a.kind!='strict'):
        p.error('grouping is available only for strict frames')
    if a.dense and a.kind!='strict':
        p.error('dense coordinates apply only to strict frames')
    if a.workers>1 and a.kind!='strict':
        p.error('worker parallelism is for independent strict frames')
    if a.kernel_driver and (a.kind!='strict' or not a.model or not a.dense or a.workers!=1
                            or not (a.lean or a.verify_only)):
        p.error('--kernel-driver requires strict --model --dense --workers 1 and --lean or --verify-only')
    if a.kind=='strict' and (not a.index or digest(a.index)!=INDEX_SHA):
        p.error('the authenticated strict index is required')
    out=a.out.resolve()
    if not a.verify_only:
        out.mkdir(parents=True,exist_ok=True)
    if a.kernel_driver and not a.verify_only:
        a.kernel_driver=a.kernel_driver.resolve()
        if not a.kernel_driver.is_file():
            raise FileNotFoundError(a.kernel_driver)
        a.lean=a.lean.resolve()
        os.environ['LEAN_SYSROOT']=str(a.lean.parents[1])
        os.environ['PATH']=str(a.lean.parent)+os.pathsep+os.environ.get('PATH','')
        exe_hash=digest(a.kernel_driver)
    want_words=a.dense and a.model and (a.lean or a.verify_only)
    driver_inputs=kernel_bank.driver_inputs() if want_words else {}
    coeff=constants()
    f=a.index.open('rb') if a.kind=='strict' else None
    end=total if a.count is None else min(total,a.start+a.size*a.count)
    stride=a.size*a.group_size
    if a.group_size>1 and (a.start%stride or (end!=total and end%stride)):
        p.error('start and end must be full module boundaries, except at EOF')
    version=None
    if a.lean or a.verify_only:
        dirs=list(map(Path,os.environ['LEAN_PATH'].split(os.pathsep)))
        if a.verify_only:
            recorded=dirs[0]/'receipts/inputs.json'
            if not recorded.is_file():
                raise ValueError(f'Missing numerical replay receipt {recorded}; put the frozen numeric directory first on LEAN_PATH')
            numeric=json.loads(recorded.read_text(encoding='utf8'))
            version=numeric['lean']
            if (not numeric.get('arithmetic_checked') or 'x86_64-w64-windows-gnu' not in version
                    or '0b77e12952ad39077d80d8bd6b66d601f225c321' not in version):
                raise ValueError('The recorded numerical checker has no completed pinned Windows build')
        else:
            version=subprocess.check_output([str(a.lean),'--version'],encoding='utf8').strip()
        if 'version 4.37.0-rc1' not in version:
            raise ValueError(version)
        os.environ['LEAN_NUM_THREADS']=str(a.threads)
        # Tie stored receipts to the full PN4 import closure used by the evaluator.
        project=Path(__file__).resolve().parents[1]
        todo=['CrossLeafComputed' if a.model and f else 'CrossCubic' if f else 'CrossWeightCore']
        if a.model and not f:
            todo.append('CrossLeafComputed')
        if a.dense:
            todo.append('CrossFrameWords')
        hashes={}
        while todo:
            mod=todo.pop()
            if mod in hashes:
                continue
            rel=Path('PN4')/(mod+'.olean')
            obj=next((d/rel for d in dirs if (d/rel).is_file()),None)
            if obj is None:
                raise FileNotFoundError(f'Missing numerical import {rel}')
            hashes[mod]=digest(obj)
            if a.verify_only:
                verified=json.loads((dirs[0]/'receipts'/('PN4.'+mod+'.ok.json')).read_text(encoding='utf8'))
                if (verified['inputs']!=numeric['modules'].get('PN4.'+mod) or verified['version']!=version or
                        verified['olean']!=hashes[mod] or verified['source']!=digest(project/'PN4'/(mod+'.lean'))):
                    raise ValueError(f'Changed numerical import PN4.{mod}')
            for line in (project/'PN4'/(mod+'.lean')).read_text(encoding='utf-8-sig').splitlines():
                if line.startswith(('import PN4.','public import PN4.')):
                    todo.append(line.split()[-1].removeprefix('PN4.'))
        signature=sha256(json.dumps([version,hashes],sort_keys=True).encode()).hexdigest()
    def check_module(name,first,n,b):
        file,obj,receipt=(out/(name+ext) for ext in ['.lean','.olean','.ok.json'])
        if a.lean:
            rc=run(out/(name+'.json'),[str(a.lean),'-j',str(a.threads),'--root='+str(out),
                                       '-o',str(obj),str(file)],a.limit_mib)
            if rc:
                raise RuntimeError(f'{name} checker exit code {rc}')
            check_axioms(b,out/(name+'.log'))
            ok=json.dumps(dict(first=first,count=n,source=sha256(b).hexdigest(),
                olean=digest(obj),imports=signature,version=version),indent=2)
            temp=receipt.with_suffix('.partial')
            temp.write_text(ok,encoding='utf8')
            temp.replace(receipt)
        print(f'{name} ({n})',flush=True)
    pending=deque()
    group=[]
    pool=ThreadPoolExecutor(max_workers=a.workers)
    try:
        if f:
            f.seek(RECORD.size*a.start)
        for first in range(a.start,end,stride):
            n=min(stride,total-first)
            records=[] if want_words else None
            if f and a.group_size>1:
                name=f'CrossFrames{first:07d}'
                parts=[]
                audits=[]
                for pos in range(first,first+n,a.size):
                    length=min(a.size,total-pos)
                    block,frame=strict(f.read(length*RECORD.size),pos,a.model,a.dense,records)
                    header,body=frame.split('namespace ',1)
                    body='namespace '+body
                    parts.append(body.replace('#print axioms numeric\n',''))
                    audits.append(f'#print axioms PN4.CrossLeaf.Archive.{block}.numeric')
                source=header+'set_option Elab.async true\n'+'\n'.join(parts+audits)+'\n'
            else:
                name,source=strict(f.read(n*RECORD.size),first,a.model,a.dense,records) if f else calibration(first+1,n,coeff,a.model)
            file,obj,receipt=(out/(name+ext) for ext in ['.lean','.olean','.ok.json'])
            b=source.encode('utf8')
            words=('\n'.join(records)+'\n').encode('ascii') if records is not None else b''
            if (a.lean or a.verify_only) and receipt.exists() and obj.exists() and file.exists():
                old=json.loads(receipt.read_text(encoding='utf8'))
                if (old.get('first')==first and old.get('count')==n and old.get('version')==version and
                        old.get('imports')==signature and old['source']==sha256(b).hexdigest()==digest(file)
                        and old['olean']==digest(obj) and (out/(name+'.log')).is_file() and
                        kernel_bank.verify_extra(old,out,name,words,digest,driver_inputs)):
                    check_axioms(b,out/(name+'.log'))
                    continue
            if a.verify_only:
                raise ValueError(f'Missing or changed {name} at zero-based {a.kind} ordinal {first} (count {n})')
            file.write_bytes(b)
            if a.kernel_driver:
                (out/(name+'.words')).write_bytes(words)
                group.append((name,first,n,b,words))
                if len(group)==a.branches:
                    kernel_bank.check_group(group,out,a.lean,a.kernel_driver,exe_hash,driver_inputs,
                                            a.limit_mib,signature,version,digest)
                    group=[]
                continue
            pending.append(pool.submit(check_module,name,first,n,b))
            if len(pending)==a.workers:
                pending.popleft().result()
        for job in pending:
            job.result()
        if group:
            kernel_bank.check_group(group,out,a.lean,a.kernel_driver,exe_hash,driver_inputs,
                                    a.limit_mib,signature,version,digest)
        if a.verify_only:
            print(f'Verified {a.kind} ordinals [{a.start}, {end}) against the frozen numerical checker.')
    finally:
        pool.shutdown(wait=True,cancel_futures=True)
        if f:
            f.close()


if __name__=='__main__':
    main()
