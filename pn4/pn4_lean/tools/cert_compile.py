"""Compile a cert_merge.py dependency order, measuring native Windows Lean.
Modules are built in the supplied directory and may import previously checked chunks there.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from functools import lru_cache
from measure import run


def file_hash(path):
    digest=sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda:stream.read(1024*1024),b''):
            digest.update(chunk)
    return digest.digest()


def source_imports(source):
    """Read the header conventions of our generated Lean modules."""
    for raw in source.decode('utf-8-sig').splitlines():
        line=raw.strip()
        if not line or line=='module' or line.startswith('--'):
            continue
        if line.startswith('public import '):
            yield line[len('public import '):].strip()
        elif line.startswith('import '):
            yield line[len('import '):].strip()
        else:
            return


def local_order(roots, directory):
    """Shared semantic adapters are local sources generated alongside the tree."""
    done=set()
    active=set()
    def visit(name):
        if name in done:
            return
        if name in active:
            raise ValueError(f'Cycle in generated module imports at {name}')
        active.add(name)
        source=directory/Path(*name.split('.')).with_suffix('.lean')
        for child in source_imports(source.read_bytes()):
            if (directory/Path(*child.split('.')).with_suffix('.lean')).is_file():
                yield from visit(child)
        active.remove(name)
        done.add(name)
        yield name
    for root in roots:
        yield from visit(root)


@lru_cache(maxsize=256)
def import_hash(path, size, timestamp):
    # A changed source or rebuilt local object receives a fresh signature.
    return file_hash(path)


def check_axioms(source, log):
    requested=re.findall(r'^#print axioms (\S+)\s*$',source.decode('utf-8'),re.M)
    if not requested:
        return
    reports=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                       log.read_text(encoding='utf-8'),re.M)
    if len(requested)!=len(reports):
        raise ValueError(f'{log}: expected {len(requested)} axiom reports, found {len(reports)}')
    allowed={'propext','Classical.choice','Quot.sound'}
    for name,(decl,axioms) in zip(requested,reports):
        if decl!=name and not decl.endswith('.'+name):
            raise ValueError(f'{log}: expected {name}, found {decl}')
        extra={a.strip() for a in axioms.split(',') if a.strip()}-allowed
        if extra:
            raise ValueError(f'{decl} uses {sorted(extra)}')


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('lean',type=Path);p.add_argument('order',type=Path)
    p.add_argument('--resume',action='store_true',help='reuse receipts whose sources, dependencies and olean match')
    p.add_argument('--bank-dir',action='append',default=[],type=Path,help='append a checked record module directory to LEAN_PATH')
    args=p.parse_args();directory=args.order.resolve().parent
    import_dirs=[directory]+[Path(d) for d in os.environ.get('LEAN_PATH','').split(os.pathsep) if d]+[d.resolve() for d in args.bank_dir]
    os.environ['LEAN_PATH']=os.pathsep.join(map(str,import_dirs))
    receipts=directory/'receipts';receipts.mkdir(exist_ok=True)
    project=Path(__file__).resolve().parents[1]
    version=subprocess.check_output([str(args.lean),'--version']).decode().strip()
    digest=sha256(version.encode())
    for obj in sorted((project/'.lake/build/lib/lean/PN4').glob('*.olean')):
        digest.update(obj.name.encode());digest.update(file_hash(obj))
    base=digest.hexdigest()
    inputs={}
    for name in local_order(json.loads(args.order.read_text(encoding='utf8')),directory):
        relative=Path(*name.split('.'))
        source=directory/relative.with_suffix('.lean');obj=directory/relative.with_suffix('.olean')
        src=source.read_bytes()
        sig=sha256(src+base.encode())
        for imported in source_imports(src):
            target=Path(*imported.split('.')).with_suffix('.olean')
            dep=next((d/target for d in import_dirs if (d/target).is_file()),None)
            if dep is None:
                raise FileNotFoundError(f'{name} requires {imported} on LEAN_PATH')
            st=dep.stat()
            sig.update(imported.encode()+b'\0'+import_hash(dep,st.st_size,st.st_mtime_ns))
            if imported in inputs:
                sig.update(inputs[imported])
        inputs[name]=sig.digest()
        state=receipts/(name+'-checked.json')
        log=receipts/(name+'.log')
        if args.resume and state.exists() and obj.exists() and log.exists():
            old=json.loads(state.read_text(encoding='utf8'))
            if old=={'input':sig.hexdigest(),'olean':file_hash(obj).hex()}:
                check_axioms(src,log)
                continue
        cmd=[str(args.lean),'-j','1','--root='+str(directory),'-o',str(obj),str(source)]
        result=run(receipts/(name+'.json'),cmd)
        if result:return result
        check_axioms(src,log)
        state.write_text(json.dumps({'input':sig.hexdigest(),'olean':file_hash(obj).hex()})+'\n',encoding='utf8')
    return 0


if __name__=='__main__':
    sys.exit(main())
