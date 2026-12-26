"""Verify the public source snapshot and archived evidence using Python 3.9+."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
REPLAY = 'pn4/replay-2026-12-14/'
# Each pair pins the outer materials ZIP and its joined Round 3 ZIP together.
PBE_ARCHIVES = {
    'v1.0.0': (
        '80723d2fcfc9282bf69bb01ed77584d4e50b788078403ad836b9c211d3827ba9',
        '7f17f760dc242b96d1a907a95cd325722f5daf918089adcb205cd5b2ffa7754c',
    ),
    'v1.0.1': (
        '8f8c0cd1c80350471e1377b1f4e4e41bf55ba1fb75967d8899cfc16046f8879e',
        '634a7db2f792c9dd0ab3f46e6e18db774a88aa20c1410ad5ac0a60d84754ea84',
    ),
}
DEFAULT_PBE_VERSION = 'v1.0.0'
PN4 = '7c456df7d95bd5e758fdcbbc487186da82884ca29b8a03cd8a2630cecc10c4d5'
INNER = 'b2bdf136e0e4b2bcc5eb787ccd7d58c662d6d283351ca3b9959d32cf37670ed4'
REVIEW = 'e33248ff2f133b1eefe4c3523bde6cd5e487a90741ad9257be2c0273f76e9b96'
REVIEW_PATH = 'pn4_global_review/PN4_global_independent_review.zip'
EVIDENCE = '4760638fecec764218f7f36b1f0685bb404b54273bdb2cfcb1ca5e9182836ab8'
MATHLIB = '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'


def require(condition, message):
    if not condition:
        raise SystemExit('FAIL: ' + message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def read_json(name):
    return json.loads((ROOT / name).read_bytes())


def manifest(path):
    rows = {}
    for line in path.read_text(encoding='utf-8').splitlines():
        match = re.fullmatch(r'([0-9a-f]{64})  (.+)', line)
        require(match and match[2] not in rows, 'invalid or duplicate entry in ' + path.name)
        name = match[2]
        require(not Path(name).is_absolute() and '..' not in Path(name).parts
                and ':' not in name and chr(92) not in name, 'unexpected path')
        rows[name] = match[1]
    return rows


def axioms(log, names):
    reports = [line for line in log.splitlines() if 'depends on axioms:' in line]
    expected = [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in names]
    require(sorted(reports) == sorted(expected), 'missing or unexpected axiom report')


def check_local():
    rows = manifest(ROOT / 'SHA256SUMS')
    require(len(rows) == 1296, 'snapshot size')
    for name, expected in rows.items():
        path = ROOT / name
        require(path.is_file() and not path.is_symlink() and file_hash(path) == expected, name)
    for case in ['pbe', 'pn4']:
        base = ROOT / case
        # Exclude Lake caches and bootstrap directories outside the archived inputs.
        roots = [base / 'lean'] if case == 'pbe' else [base / x for x in
                 ['pn4_lean', 'generated-tree', 'audit', 'replay-2026-12-14']]
        actual = set()
        for start in roots:
            for directory, dirs, files in os.walk(start):
                dirs[:] = [d for d in dirs if d != '.lake']
                for name in files:
                    if name.endswith('.lean'):
                        actual.add((Path(directory) / name).relative_to(ROOT).as_posix())
        require(actual == {p for p in rows if p.startswith(case + '/') and p.endswith('.lean')},
                'Lean inventory in ' + case)
        pkg = 'pbe/lean' if case == 'pbe' else 'pn4/pn4_lean'
        require((ROOT / pkg / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1',
                'toolchain in ' + pkg)
        lock = read_json(pkg + '/lake-manifest.json')['packages']
        require([p['rev'] for p in lock if p['name'] == 'mathlib'] == [MATHLIB], 'mathlib pin')
    order = read_json('pn4/generated-tree/MergedAll-order.json')
    require(len(order) == 821 and order[-1] == 'MergedAll' and
            set(order) == {p.stem for p in (ROOT / 'pn4/generated-tree').glob('*.lean')},
            'tree inventory')
    ev = ROOT / REPLAY
    sums = manifest(ev / 'SHA256SUMS.txt')
    require(len(sums) == 17 and all(rows.get(REPLAY + k) == v for k, v in sums.items()),
            'replay checksums')
    require(rows[REPLAY + 'TopAudit.lean'] == rows['pn4/audit/TopAudit.lean'], 'audit source')
    for name in ('full', 'verify', 'Declarations'):
        require((ev / (name + '.exit')).read_text().strip() == '0', name)
    require('replaying MergedAll' in (ev / 'RootRecheck.log').read_text(), 'root replay log')
    obj = read_json(REPLAY + 'MergedAll-checked.json')['olean']
    for name in ('MergedAll', 'RootRecheck', 'TopAudit'):
        receipt = read_json(REPLAY + name + '.json')
        require(receipt['exit_code'] == 0, name)
        if name != 'MergedAll':
            require(receipt['merged_all_olean_sha256'] == obj, name + ' object')
    summary = read_json(REPLAY + 'summary.json')
    coverage = summary['coverage']
    require(coverage['root_sha256'] == rows['pn4/generated-tree/MergedAll.lean'] and
            coverage['modules'] == len(order) and
            sum(coverage['leaves'].values()) == coverage['total'] == 6584630, 'coverage')
    names = ['PN4.Archive.MergedAll.' + n for n in
             ('safe', 'original', 'global_bound', 'equality_iff', 'equality_count', 'rank_two_strict')]
    names += ['PN4.reference_attains', 'PN4.FinalAudit.lower_bound',
              'PN4.FinalAudit.equality', 'PN4.FinalAudit.count']
    axioms((ev / 'Declarations.log').read_text(encoding='utf-8'), names)
    axioms((ROOT / 'pbe/lean/verify.log').read_text(encoding='utf-8'),
           ['PBE.qSpec_eq_checkers', 'PBE.qSpec_zero'])
    print(f'PASS: {len(rows)} snapshot files, toolchains, tree inventory and archived evidence')
    return rows


def compare(rows, archive, mapping, prefix, ignore=()):
    expected = {n for n in rows if n.startswith(prefix) and n not in ignore}
    require(set(mapping) == expected, 'archive inventory ' + prefix)
    for name, member in mapping.items():
        require(rows[name] == digest(archive.read(member)), 'archive mismatch for ' + name)
    print(f'PASS: {len(mapping)} files matched the pinned archive under {prefix}')


def check_pbe(rows, path, version=DEFAULT_PBE_VERSION):
    outer_sha, joined_sha = PBE_ARCHIVES[version]
    require(file_hash(path) == outer_sha, f'PBE outer ZIP ({version})')
    with ZipFile(path) as outer, tempfile.TemporaryFile() as joined:
        stem = 'PBE_round3_Windows_full_audited.zip.'
        parts = sorted(n for n in outer.namelist() if n.rsplit('/', 1)[-1].startswith(stem))
        require(len(parts) == 5, 'PBE volume count')
        base = parts[0].rpartition('/')[0]
        require(parts == [f'{base}/{stem}{i:03d}' for i in range(1, 6)], 'PBE volume names')
        for name in parts:
            with outer.open(name) as part:
                shutil.copyfileobj(part, joined)
        joined.seek(0)
        h = hashlib.sha256()
        for chunk in iter(lambda: joined.read(1048576), b''):
            h.update(chunk)
        require(h.hexdigest() == joined_sha, f'PBE joined ZIP ({version})')
        with ZipFile(joined) as archive:
            prefix = 'PBE_round3_Lean_Windows_2026-12-01/round3/'
            mapping = {}
            for name in archive.namelist():
                if name.startswith(prefix + 'lean/') or name == prefix + 'lean-replay/verify.log':
                    local = 'pbe/' + name[len(prefix):]
                    require(local not in mapping, 'duplicate PBE member ' + local)
                    mapping[local] = name
            require(len(mapping) == 20, 'PBE snapshot size')
            compare(rows, archive, mapping, 'pbe/')


def check_pn4(rows, path, prepare):
    require(file_hash(path) == PN4, 'PN4 outer ZIP')
    with ZipFile(path) as outer:
        data = outer.read('agentresearchtrails-pn4-materials-2026-12-09/02 PN4 五维熵最小值/'
                          '最终证明/PN4_Lean4_verified_7051735e4e8c.zip')
    require(digest(data) == INNER, 'PN4 Lean ZIP')
    with ZipFile(io.BytesIO(data)) as archive:
        mapping = {'pn4/' + n: n for n in archive.namelist()
                   if n.startswith(('pn4_lean/', 'generated-tree/', 'audit/driver-sources/'))
                   or n == 'audit/TopAudit.lean'}
        require(sum(n.endswith('.lean') for n in mapping) == 1192, 'PN4 Lean sources')
        compare(rows, archive, mapping, 'pn4/', [n for n in rows if n.startswith(REPLAY)])
        review = archive.read(REVIEW_PATH)
    require(digest(review) == REVIEW, 'PN4 review ZIP')
    if prepare:
        target = ROOT / 'pn4' / REVIEW_PATH
        target.parent.mkdir(parents=True, exist_ok=True)
        if not target.exists():
            with target.open('xb') as f:
                f.write(review)
        require(file_hash(target) == REVIEW, 'existing review archive differs')
        print('PASS: verified the local Windows replay input at pn4/' + REVIEW_PATH)


def check_replay(rows, path):
    require(file_hash(path) == EVIDENCE, 'Windows evidence ZIP')
    with ZipFile(path) as archive:
        mapping = {REPLAY + Path(n).name: n for n in archive.namelist()}
        compare(rows, archive, mapping, REPLAY, [REPLAY + 'LICENSE.md'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for opt in ['pbe', 'pn4', 'replay']:
        parser.add_argument('--' + opt, type=Path, metavar='ZIP')
    parser.add_argument('--pbe-version', choices=PBE_ARCHIVES,
                        help=f'expected PBE materials version (default: {DEFAULT_PBE_VERSION})')
    parser.add_argument('--prepare-pn4', action='store_true',
                        help='place the verified review archive in the local checkout')
    parser.add_argument('--pbe-audit', type=Path, metavar='LOG')
    args = parser.parse_args()
    if args.prepare_pn4 and not args.pn4:
        parser.error('--prepare-pn4 requires --pn4 ZIP')
    if args.pbe_version and not args.pbe:
        parser.error('--pbe-version requires --pbe ZIP')
    snapshot = check_local()
    if args.pbe:
        check_pbe(snapshot, args.pbe, args.pbe_version or DEFAULT_PBE_VERSION)
    if args.replay:
        check_replay(snapshot, args.replay)
    if args.pn4:
        check_pn4(snapshot, args.pn4, args.prepare_pn4)
    if args.pbe_audit:
        axioms(args.pbe_audit.read_text(encoding='utf-8'), ['PBE.qSpec_eq_checkers', 'PBE.qSpec_zero'])
        print('PASS: supplied PBE audit contains both expected axiom reports')
