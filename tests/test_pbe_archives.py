"""Exercise the archive checks offline with tiny ZIPs of the 20 real snapshot files."""
from importlib.util import module_from_spec, spec_from_file_location
from io import BytesIO
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from zipfile import ZipFile

spec = spec_from_file_location('check', Path(__file__).resolve().parents[1] / 'scripts/check.py')
check = module_from_spec(spec)
spec.loader.exec_module(check)


class PbeArchives(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.path = Path(work.name) / 'materials.zip'
        self.rows = check.manifest(check.ROOT / 'SHA256SUMS')
        self.members = {name[4:]: (check.ROOT / name).read_bytes()
                        for name in self.rows if name.startswith('pbe/')}
        self.assertEqual(len(self.members), 20)

    def pack(self, volumes=(1, 2, 3, 4, 5), duplicate=None):
        joined = BytesIO()
        with ZipFile(joined, 'w') as inner:
            for name, data in self.members.items():
                path = 'PBE_round3_Lean_Windows_2026-12-01/round3/' + name
                inner.writestr(path, data)
                if name == duplicate:
                    with self.assertWarns(UserWarning):
                        inner.writestr(path, data)
        data = joined.getvalue()
        step = len(data) // len(volumes)
        with ZipFile(self.path, 'w') as outer:
            for index, part in enumerate(volumes):
                end = (index + 1) * step if index + 1 < len(volumes) else len(data)
                name = f'case/volumes/PBE_round3_Windows_full_audited.zip.{part:03d}'
                outer.writestr(name, data[index * step:end])
        return check.file_hash(self.path), check.digest(data)

    def test_default_is_historical_and_candidate_requires_opt_in(self):
        candidate = self.pack()
        candidate_bytes = self.path.read_bytes()
        self.members['notes.txt'] = b'other edition'
        historical = self.pack()
        with patch.dict(check.PBE_ARCHIVES, {'v1.0.0': historical, 'v1.0.1': candidate}):
            check.check_pbe(self.rows, self.path)
            with self.assertRaisesRegex(SystemExit, 'PBE outer ZIP'):
                check.check_pbe(self.rows, self.path, 'v1.0.1')
            self.path.write_bytes(candidate_bytes)
            check.check_pbe(self.rows, self.path, 'v1.0.1')
            with self.assertRaisesRegex(SystemExit, 'PBE outer ZIP'):
                check.check_pbe(self.rows, self.path)

    def test_wrong_joined_digest(self):
        outer, _ = self.pack()
        with patch.dict(check.PBE_ARCHIVES, {'v1.0.1': (outer, '0' * 64)}):
            with self.assertRaisesRegex(SystemExit, 'PBE joined ZIP'):
                check.check_pbe(self.rows, self.path, 'v1.0.1')

    def test_volume_count_and_sequence(self):
        for parts in [(1, 2, 3, 4), (1, 2, 3, 4, 6), (1, 2, 3, 4, 5, 6)]:
            with self.subTest(parts=parts), patch.dict(check.PBE_ARCHIVES, {'v1.0.1': self.pack(parts)}):
                with self.assertRaisesRegex(SystemExit, 'PBE volume'):
                    check.check_pbe(self.rows, self.path, 'v1.0.1')

    def test_repinned_zip_cannot_change_a_source_or_replay(self):
        for name in ('lean/PBE.lean', 'lean-replay/verify.log'):
            with self.subTest(name=name), patch.dict(self.members, {name: b'changed'}):
                with patch.dict(check.PBE_ARCHIVES, {'v1.0.1': self.pack()}):
                    with self.assertRaisesRegex(SystemExit, 'archive mismatch for pbe/' + name):
                        check.check_pbe(self.rows, self.path, 'v1.0.1')

    def test_missing_replay(self):
        del self.members['lean-replay/verify.log']
        with patch.dict(check.PBE_ARCHIVES, {'v1.0.1': self.pack()}):
            with self.assertRaisesRegex(SystemExit, 'PBE snapshot size'):
                check.check_pbe(self.rows, self.path, 'v1.0.1')

    def test_duplicate_replay(self):
        pins = self.pack(duplicate='lean-replay/verify.log')
        with patch.dict(check.PBE_ARCHIVES, {'v1.0.1': pins}):
            with self.assertRaisesRegex(SystemExit, 'duplicate PBE member'):
                check.check_pbe(self.rows, self.path, 'v1.0.1')

    def test_version_alone_is_an_error(self):
        result = subprocess.run([sys.executable, '-I', check.__file__, '--pbe-version', 'v1.0.1'],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn('--pbe-version requires --pbe ZIP', result.stderr)
