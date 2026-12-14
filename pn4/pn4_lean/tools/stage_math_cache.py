"""Place existing PN4 prerequisites beside finite proofs in Lean's package root."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess


def stage(project, dest, targets, keep, lean):
    compiled = project / '.lake/build/lib/lean'
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        module = Path(*name.split('.'))
        out = dest / module
        if name in keep:
            if not out.with_suffix('.olean').is_file():
                raise FileNotFoundError(out.with_suffix('.olean'))
            return
        with (project / module.with_suffix('.lean')).open(encoding='utf-8-sig') as source:
            for line in source:
                imp = re.match(r'^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(PN4(?:\.\w+)+)\s*$', line.strip())
                if imp:
                    visit(imp[1])
        base = compiled / module
        out.parent.mkdir(parents=True, exist_ok=True)
        if not base.with_suffix('.olean').is_file():
            if lean is None:
                raise FileNotFoundError(f'Missing built prerequisite: {base.with_suffix(".olean")}')
            print(f'Compiling missing {name} from source', flush=True)
            subprocess.run([str(lean), '-j', '1', '--root='+str(project), '-o',
                            str(out.with_suffix('.olean')), str(project/module.with_suffix('.lean'))], check=True)
            return
        for ext in ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig'):
            f = base.with_suffix(ext)
            if f.is_file():
                shutil.copyfile(f, out.with_suffix(ext))

    for target in targets:
        visit(target)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('project', type=Path)
    p.add_argument('dest', type=Path)
    p.add_argument('targets', nargs='+')
    p.add_argument('--keep', action='append', default=[])
    p.add_argument('--lean', type=Path, help='Compile missing prerequisites sequentially')
    args = p.parse_args()
    stage(args.project, args.dest, args.targets, set(args.keep), args.lean)
