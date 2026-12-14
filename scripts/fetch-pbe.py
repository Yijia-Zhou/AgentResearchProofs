"""Optional shallow bootstrap for a fresh PBE checkout in Linux CI."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess

PBE = Path(__file__).resolve().parents[1] / 'pbe/lean'


def fetch(package):
    dest = PBE / '.lake/packages' / package['name']
    dest.mkdir(parents=True)

    def git(*args):
        return subprocess.check_output(['git', *args], cwd=dest, text=True).strip()

    git('init', '-q')
    git('remote', 'add', 'origin', package['url'])
    git('fetch', '--depth=1', 'origin', package['rev'])
    git('checkout', '--detach', 'FETCH_HEAD')
    if git('rev-parse', 'HEAD') != package['rev']:
        raise SystemExit('Revision mismatch for ' + package['name'])


if __name__ == '__main__':
    packages = json.loads((PBE / 'lake-manifest.json').read_bytes())['packages']
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(fetch, packages))
