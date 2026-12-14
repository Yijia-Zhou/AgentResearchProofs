"""Assemble checked domain batches into a theorem, at most 16 data imports per group."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import sys

from measure import run


def group_source(index, modules, count):
    ns = 'PN4.Certificate.Domain.'
    name = f'g{index}'
    declarations = [
        'import PN4.CertificateDomainInt',
        *(f'import {mod}' for mod in modules),
        'noncomputable section', 'namespace PN4.Certificate.Domain.Archive',
        'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0',
        f'noncomputable def {name} : List (List Nat) := [' + ','.join(ns+mod+'.records' for mod in modules) + ']',
        f'theorem {name}_ok : {name}.all (fun b => b.all PN4.DomainInt.verify) = true := by',
        f'  simp only [{name},List.all_cons,List.all_nil,Bool.true_and,' +
        ','.join(ns+mod+'.all_ok' for mod in modules) + ']',
        f'theorem {name}_size : ({name}.map List.length).sum = {count} := by decide +kernel',
        'end PN4.Certificate.Domain.Archive']
    return '\n'.join(declarations) + '\n'


def aggregate_source(group_modules, count):
    names = [f'g{n}' for n in range(len(group_modules))]
    declarations = [
        'import PN4.CertificateDomainIntSound',
        *(f'import {mod}' for mod in group_modules),
        'noncomputable section', 'namespace PN4.Certificate.Domain.Archive',
        'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0',
        'noncomputable def groups : List (List (List Nat)) := [' + ','.join(names) + ']',
        'theorem checked : groups.all (fun g => g.all (fun b => b.all PN4.DomainInt.verify)) = true := by',
        '  simp only [groups,List.all_cons,List.all_nil,Bool.true_and,' + ','.join(s+'_ok' for s in names) + ']',
        f'theorem count : ((groups.flatten.map List.length).sum) = {count} := by',
        '  simp only [groups,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil,List.sum_append,List.sum_nil,' +
        ','.join(s+'_size' for s in names) + ']',
        '  <;> decide +kernel',
        'theorem excludes {g b} {p : Nat} (hg : g ∈ groups) (hb : b ∈ g) (hp : p ∈ b)',
        '    {x : Fin 8 → ℝ} (hx : contains (List.ofFn (PN4.DomainInt.bounds p)) x) : ¬ Eligible x :=',
        '  fast_packed_excludes (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked g hg) b hb) p hp) hx',
        '#print axioms excludes', '#print axioms count', 'end PN4.Certificate.Domain.Archive']
    return '\n'.join(declarations) + '\n'


def compile_source(lean, directory, module, source):
    file = directory/(module+'.lean')
    file.write_bytes(source.encode('utf8'))
    cmd = [str(lean), '-j', '1', '--root='+str(directory), '-o', str(file.with_suffix('.olean')), str(file)]
    if run(directory/'receipts'/(module+'.json'), cmd):
        raise RuntimeError(f'{module} failed; inspect receipts/{module}.log')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean', type=Path)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--pilot', type=int, help='use this many leading modules for an independent pilot')
    args = parser.parse_args()
    directory = Path(os.path.abspath(args.directory))
    files = sorted(directory.glob('DomainBlock*.lean'))
    if args.pilot is not None:
        if not 0 < args.pilot <= len(files):
            raise ValueError('Pilot count out of range')
        files = files[:args.pilot]
    if not files:
        raise ValueError('No domain batches found')

    # Search the single staged PN4 package root and the generated top-level DomainBlock modules.
    if 'LEAN_PATH' not in os.environ:
        raise ValueError('Run cert_domain_replay.ps1 or use lake env for the fixed mathematical dependencies')
    os.environ['LEAN_PATH'] += os.pathsep+str(directory)
    checker = sha256((directory/'PN4/CertificateDomainInt.lean').read_bytes()).hexdigest()
    groups = []
    total = 0
    for offset in range(0, len(files), 16):
        modules = []
        count = 0
        for i, file in enumerate(files[offset:offset+16], offset):
            mod = f'DomainBlock{i:05d}'
            if file.stem != mod:
                raise ValueError('Gap in module sequence '+mod)
            receipt = json.loads((directory/'receipts'/(mod+'.json')).read_text(encoding='utf8'))
            data = file.read_bytes()
            if not (receipt['return_code'] == 0 and receipt['checker'] == checker and
                    receipt['source'] == sha256(data).hexdigest() and
                    receipt['olean'] == sha256(file.with_suffix('.olean').read_bytes()).hexdigest()):
                raise ValueError('Missing or changed successful build: '+mod)
            modules.append(mod)
            count += data.count(b'0x')
        group = f'DomainSummary{offset//16:03}' if args.pilot is None else f'DomainPilot{args.pilot}Summary{offset//16:03}'
        compile_source(args.lean, directory, group, group_source(offset//16, modules, count))
        groups.append(group)
        total += count
    required = total if args.pilot is not None else 1131134
    if total != required:
        raise ValueError(f'Expected {required} domain records; found {total}')
    aggregate = 'AllDomain' if args.pilot is None else 'AllDomainPilot'
    compile_source(args.lean, directory, aggregate, aggregate_source(groups, required))
    return 0


if __name__ == '__main__':
    sys.exit(main())
