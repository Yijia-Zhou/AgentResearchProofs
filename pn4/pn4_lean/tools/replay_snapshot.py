"""Freeze and verify the local PN4 sources used by the Windows replay."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import shutil


ENTRY = ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'PN4.lean', 'Audit.lean')


def sources(root):
    files = {s: root / s for s in ENTRY if (root / s).is_file()}
    for script in ('Replay.ps1','ReplayFull.ps1'):
        if (root/script).is_file():
            files[script]=root/script
    for directory, suffixes in [('PN4', {'.lean'}), ('tools', {'.py', '.ps1', '.cpp'})]:
        for item in (root / directory).rglob('*'):
            if '.lake' not in item.relative_to(root).parts and item.is_file() and item.suffix in suffixes:
                files[item.relative_to(root).as_posix()] = item
    for directory,entries in [('kernel_frames',['KernelFrames.lean']),('kernel_domain',['DomainKernel.lean','DomainKernelJoin.lean'])]:
        for name in [*entries,'lakefile.toml','lean-toolchain']:
            rel=f'tools/{directory}/{name}'
            if (root/rel).is_file():
                files[rel]=root/rel
    return files


def hashes(files):
    return {name: sha256(file.read_bytes()).hexdigest() for name,file in files.items()}


def verify(actual, expected, label):
    for name in sorted(actual.keys()|expected.keys()):
        if actual.get(name)!=expected.get(name):
            raise ValueError(f'{label}: {name}')


def snapshot(project, destination, verify_only=False):
    source = sources(project)
    if any(name not in source for name in ENTRY):
        raise ValueError('Incomplete source project')
    copy = sources(destination)
    receipt = destination / 'receipts/source-snapshot.json'
    if receipt.exists():
        expected = json.loads(receipt.read_text(encoding='utf8'))
        verify(hashes(copy),expected,'Changed frozen replay input')
    else:
        if verify_only:
            raise ValueError('No frozen source receipt for verification-only replay')
        legacy = (destination / 'receipts/toolchain.txt').is_file()
        if not legacy:
            # Finish a first copy interrupted before any tools could run.
            for name,file in source.items():
                target=destination/name
                if not target.is_file():
                    target.parent.mkdir(parents=True,exist_ok=True)
                    temp=target.with_suffix(target.suffix+'.snapshot-partial')
                    shutil.copyfile(file,temp)
                    temp.replace(target)
            copy=sources(destination)
            verify(hashes(copy),hashes(source),'Source snapshot differs from the project')
        expected=hashes(copy)
    for name in ENTRY:
        if name not in copy:
            raise ValueError(f'Missing frozen entry: {name}')
    # Numeric data may have been built in another directory. Keep their PN4
    # declarations and all mathematical imports consistent with this project.
    for name,file in copy.items():
        if name in ENTRY or name.startswith('PN4/'):
            if name not in source or sha256(source[name].read_bytes()).hexdigest()!=expected[name]:
                raise ValueError(f'Changed frozen mathematical input: {name}')
    if not receipt.exists():
        receipt.parent.mkdir(parents=True,exist_ok=True)
        tmp=receipt.with_suffix('.partial')
        tmp.write_text(json.dumps(expected,sort_keys=True,indent=2)+'\n',encoding='utf8')
        tmp.replace(receipt)
    return len(expected)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('project',type=Path)
    parser.add_argument('destination',type=Path)
    parser.add_argument('--verify-only',action='store_true')
    args=parser.parse_args()
    print(f'{snapshot(args.project.resolve(),args.destination.resolve(),args.verify_only)} frozen files checked')
