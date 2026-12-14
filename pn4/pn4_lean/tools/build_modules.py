"""Build the requested PN4 import graph with bounded parallelism and native lean.exe.
Start in the fresh project directory prepared by Replay.ps1. No PN4 object files
are read from outside the output directory. Each successful process writes its
elapsed time, peak commit and source hash to receipts/modules.jsonl.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from time import perf_counter

def build(lean, cache, targets, jobs, resume=False, extra_libs=(), verify_only=False):
    root = Path.cwd()
    output = root / '.lake/build/lib/lean'
    reports = root / 'receipts'
    output.mkdir(parents=True, exist_ok=True)
    reports.mkdir(exist_ok=True)
    logs = reports / 'modules'
    logs.mkdir(exist_ok=True)
    manifest = json.loads((root / 'lake-manifest.json').read_text(encoding='utf-8-sig'))
    env = os.environ.copy()
    extra_libs=[p.resolve() for p in extra_libs]
    env['LEAN_PATH'] = os.pathsep.join([str(output)]+[str(p) for p in extra_libs]+[
        str(cache / pkg['name'] / '.lake/build/lib/lean') for pkg in manifest['packages']])
    env['LEAN_NUM_THREADS'] = '1'
    deps = {}
    external = {}
    files = {}
    def visit(name):
        if name in deps:
            return
        file = Path(*name.split('.')).with_suffix('.lean')
        files[name] = file
        with file.open(encoding='utf-8-sig') as source:
            imported = set()
            external[name] = {}
            for line in source:
                m = re.match(r'^(?:(?:public|meta) )*import\s+([\w.]+)\s*$', line.strip())
                if m and (m[1] == 'PN4' or m[1].startswith('PN4.')):
                    imported.add(m[1])
                elif m and extra_libs:
                    rel=Path(*m[1].split('.')).with_suffix('.olean')
                    obj=next((d/rel for d in extra_libs if (d/rel).is_file()),None)
                    if obj is not None:
                        external[name][m[1]]=sha256(obj.read_bytes()).hexdigest()
                elif line.startswith(('namespace ', 'noncomputable ', 'public section', '@[expose]')):
                    break
        deps[name] = imported
        for child in imported:
            visit(child)
    for name in targets:
        visit(name)
    def compile_module(name):
        file = files[name]
        dest = output / file.with_suffix('.olean')
        dest.parent.mkdir(parents=True, exist_ok=True)
        cmd = [str(lean), '-o', str(dest), str(file)]
        start = perf_counter()
        log = logs / (name + '.log')
        with log.open('wb') as sink:
            proc = subprocess.Popen(cmd, env=env, stdout=sink, stderr=subprocess.STDOUT)
            code = proc.wait()
        if code != 0:
            raise RuntimeError(f'{name} failed ({code}). See {log}\n' +
                               log.read_text(encoding='utf-8', errors='replace')[-2500:])
        return dict(module=name, command=cmd, elapsed_seconds=round(perf_counter()-start,3),
                    sha256=sha256(file.read_bytes()).hexdigest(), exit_code=code,
                    olean_sha256=sha256(dest.read_bytes()).hexdigest(), extra_imports=external[name])
    done = set()
    pending = set(files)
    active = {}
    ledger = reports / 'modules.jsonl'
    if resume or verify_only:
        version = subprocess.check_output([str(lean), '--version'], encoding='utf-8').strip()
        if (reports/'toolchain.txt').read_text(encoding='utf-8-sig').strip() != version:
            raise RuntimeError('Replay toolchain differs from the original clean run')
        # Ledger order is topological. Only reuse successful local builds with intact
        # inputs. Legacy rows record exit status and source digest but no object digest.
        rows = {}
        if verify_only and not ledger.is_file():
            raise RuntimeError('Missing build ledger for verification-only replay')
        for line in ledger.read_text(encoding='utf-8').splitlines() if ledger.is_file() else ():
            record = json.loads(line)
            rows.pop(record['module'], None)
            rows[record['module']] = record
        for name, record in rows.items():
            if name not in files or not deps[name] <= done or record.get('exit_code') != 0:
                continue
            source = files[name]
            obj = output / source.with_suffix('.olean')
            if not obj.is_file() or obj.stat().st_size == 0 or Path(record['command'][-2]) != obj:
                continue
            if record['sha256'] != sha256(source.read_bytes()).hexdigest():
                continue
            if record.get('extra_imports',{})!=external[name]:
                continue
            if verify_only and 'olean_sha256' not in record:
                continue
            if 'olean_sha256' in record and record['olean_sha256'] != sha256(obj.read_bytes()).hexdigest():
                continue
            if any((output/files[d].with_suffix('.olean')).stat().st_mtime_ns > obj.stat().st_mtime_ns
                   for d in deps[name]):
                continue
            done.add(name)
        pending -= done
        print(f'Reusing {len(done)} successful clean-directory builds; {len(pending)} remaining.', flush=True)
    if verify_only:
        if pending:
            raise RuntimeError('Missing verified build inputs or outputs: '+', '.join(sorted(pending)[:8]))
        return
    with ledger.open('a' if resume else 'w', encoding='utf-8') as records, ThreadPoolExecutor(max_workers=jobs) as workers:
        while pending or active:
            for name in sorted(pending):
                if len(active) >= jobs:
                    break
                if deps[name] <= done:
                    active[workers.submit(compile_module, name)] = name
                    pending.remove(name)
            if not active:
                raise RuntimeError('Cyclic module dependency')
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in finished:
                result = future.result()
                done.add(active.pop(future))
                records.write(json.dumps(result) + '\n')
                records.flush()
    print(f'{len(done)} native Lean modules built.')

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs', type=int, default=2, choices=range(1,9))
    p.add_argument('--lean', type=Path, required=True)
    p.add_argument('--cache', type=Path, required=True)
    p.add_argument('--resume', action='store_true', help='reuse successful builds in the same clean replay directory')
    p.add_argument('--verify-only', action='store_true', help='require the entire graph to have intact build receipts and objects')
    p.add_argument('--extra-lib', action='append', default=[], type=Path,
                   help='additional library of generated, kernel-checked top-level modules')
    p.add_argument('targets', nargs='+')
    args = p.parse_args()
    build(args.lean, args.cache, args.targets, args.jobs, args.resume, args.extra_lib, args.verify_only)
