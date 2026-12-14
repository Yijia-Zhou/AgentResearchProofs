"""Build ordered strict-leaf batches with a single native Lean process at a time.

The external index locates witnesses. BankGlue checks their actual endpoints.
Resume revalidates the generated Lean source, toolchain, dependency signature
and compiled object for each completed batch.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess
from cert_bank_glue import load_tree
from cert_samples import ROOT
from measure import run


RECORD = struct.Struct('<I16H')
COUNT = 5387228


def digest(path):
    h = sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024*1024), b''):
            h.update(chunk)
    return h.hexdigest()


def make_index(archive, destination):
    raw = load_tree(archive)
    box = list(ROOT)
    cursor = count = 0
    tmp = destination.with_suffix('.partial')
    with tmp.open('wb', buffering=1024*1024) as out:
        def visit(prefix):
            nonlocal cursor, count
            offset = cursor
            if prefix:
                tag = max(range(8), key=lambda j: box[j][1]-box[j][0])
            else:
                tag = raw[cursor]
                cursor += 1
            if tag >= 8:
                if tag == 8:
                    out.write(RECORD.pack(offset, *(v+16384 for pair in box for v in pair)))
                    count += 1
                elif tag > 10:
                    raise ValueError(f'Invalid tag at {offset}')
                return
            lo, hi = box[tag]
            if hi <= lo or (hi-lo)%4:
                raise ValueError(f'Invalid split at {offset}')
            mid = (lo+hi)//2
            next_prefix = max(0, prefix-1)
            box[tag] = (lo, mid)
            visit(next_prefix)
            box[tag] = (mid, hi)
            visit(next_prefix)
            box[tag] = (lo, hi)
        visit(8)
    if cursor != len(raw) or count != COUNT or tmp.stat().st_size != count*RECORD.size:
        raise ValueError('Incomplete strict-bank index')
    tmp.replace(destination)


def source_for(data, checker='PN4.StrictFast.gridCheck', *, wide=False):
    first = struct.unpack_from('<I', data)[0]
    items = [int.from_bytes(data[i+4:i+RECORD.size], 'little') for i in range(0,len(data),RECORD.size)]
    ns = 'PN4.Certificate.StrictBatch' + str(first)
    scalar = f'batch.all (fun q => {checker} PN4.LogGrid.lookup (PN4.StrictFast.unpackBox q)) = true'
    if wide:
        imports = 'import PN4.StrictWideBank'
        packed = 'batch.all (fun q => PN4.StrictWide.check PN4.LogGrid.lookup (PN4.StrictFast.unpackBox q)) = true'
        proof = (f'theorem wideAccepted : {packed} := by decide +kernel\n'
                 f'theorem accepted : {scalar} := PN4.StrictWide.bankTransfer batch wideAccepted')
    else:
        imports = 'import PN4.EqualityGridCore\nimport PN4.LogGridLookup'
        proof = f'theorem accepted : {scalar} := by decide +kernel'
    source = (imports + '\nnamespace ' + ns +
              '\nset_option maxHeartbeats 0\nset_option maxRecDepth 65536\n' +
              'def batch : List Nat := [\n' + ',\n'.join(f'  0x{key:x}' for key in items) +
              ']\n' + proof + '\n#print axioms accepted\nend ' + ns + '\n')
    return source.encode('utf-8'), first


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive', type=Path)
    p.add_argument('directory', type=Path)
    p.add_argument('--prepare-only', action='store_true')
    p.add_argument('--lean', type=Path)
    p.add_argument('--library', type=Path, help='PN4 library containing EqualityGridCore and LogGridLookup')
    p.add_argument('--start', type=int, default=0, help='zero-based batch number')
    p.add_argument('--count', type=int, help='number of batches (default: all remaining)')
    p.add_argument('--size', type=int, default=64)
    p.add_argument('--wide', action='store_true', help='Use the checked packed numerical core, retaining the scalar theorem type')
    args = p.parse_args()
    if args.size < 1 or args.start < 0 or (args.count is not None and args.count < 1):
        p.error('Invalid batch range')
    dest = args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=True)
    index = dest/'strict-index.bin'
    metadata = dest/'index.json'
    archive_sha = digest(args.archive)
    if not metadata.exists():
        make_index(args.archive,index)
        metadata.write_text(json.dumps(dict(archive_sha256=archive_sha,sha256=digest(index),
                                            count=COUNT,bytes=index.stat().st_size),indent=2),encoding='utf-8')
    meta = json.loads(metadata.read_text(encoding='utf-8'))
    if (archive_sha != meta['archive_sha256'] or digest(index) != meta['sha256']
            or index.stat().st_size != RECORD.size*COUNT):
        raise ValueError('Strict index integrity check failed')
    if args.prepare_only:
        print(json.dumps(meta))
        return
    if args.lean is None or args.library is None:
        p.error('--lean and --library required for kernel checking')
    lib = args.library.resolve()
    lean = args.lean.resolve()
    version = subprocess.check_output([str(lean),'--version'],encoding='utf-8').strip()
    if 'version 4.37.0-rc1' not in version:
        raise ValueError(version)
    signature = sha256((version+'\n'+meta['sha256']).encode())
    # Hash the finite numerical import graph, including the full shared table.
    todo = ['PN4.StrictWideBank'] if args.wide else ['PN4.EqualityGridCore','PN4.LogGridLookup']
    seen = set()
    project = Path(__file__).resolve().parents[1]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        rel = Path(*name.split('.'))
        signature.update(digest(lib/rel.with_suffix('.olean')).encode())
        with (project/rel.with_suffix('.lean')).open(encoding='utf-8-sig') as f:
            for line in f:
                if line.startswith(('import PN4.', 'public import PN4.')):
                    todo.append(line.strip().split()[-1])
                elif line.startswith('namespace '):
                    break
    config = dict(size=args.size,imports=signature.hexdigest(),version=version)
    cfg = dest/'kernel-config.json'
    if cfg.exists() and json.loads(cfg.read_text(encoding='utf-8')) != config:
        raise ValueError('Use a different run directory for a changed kernel or batch size')
    cfg.write_text(json.dumps(config,indent=2),encoding='utf-8')
    os.environ['LEAN_PATH'] = str(lib)
    os.environ['LEAN_NUM_THREADS'] = '1'
    receipt_dir = dest/'receipts'
    receipt_dir.mkdir(exist_ok=True)
    total = (COUNT+args.size-1)//args.size
    end = total if args.count is None else args.start + args.count
    if not 0 <= args.start < end <= total:
        p.error(f'Range exceeds {total} batches')
    with index.open('rb') as f:
        f.seek(args.start * args.size * RECORD.size)
        for batch_id in range(args.start,end):
            data = f.read(args.size*RECORD.size)
            content, offset = source_for(data, wide=args.wide)
            name = f'StrictGrid{batch_id:05d}'
            file, obj = dest/(name+'.lean'), dest/(name+'.olean')
            proof = receipt_dir/(name+'-ok.json')
            h = sha256(content).hexdigest()
            if proof.is_file() and obj.is_file() and file.is_file():
                old = json.loads(proof.read_text(encoding='utf-8'))
                if old['source_sha256'] == h == digest(file) and old['olean_sha256'] == digest(obj):
                    continue
            file.write_bytes(content)
            cmd = [str(lean),'-j','1','--root='+str(dest),'-o',str(obj),str(file)]
            rc = run(receipt_dir/(name+'.json'),cmd)
            if rc:
                raise SystemExit(rc)
            proof.write_text(json.dumps(dict(first_strict=batch_id*args.size,first_offset=offset,
                 leaves=len(data)//RECORD.size,source_sha256=h,olean_sha256=digest(obj)),indent=2),encoding='utf-8')
            print(f'{name}: {len(data)//RECORD.size} strict leaves verified.', flush=True)


if __name__ == '__main__':
    main()


