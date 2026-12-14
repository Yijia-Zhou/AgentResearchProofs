"""Write compact endpoint comparisons for existing cert_bank_glue.py tree modules.

Each input box, original Shape, semantic bank and bank slice is retained. The
generated proof compares canonical endpoint integers and checks its decoded input.
The destination must differ from the existing tree. Ordinary top-level merge
modules can import these outputs without any change to their theorem names.
"""
import argparse
import ast
from pathlib import Path

def pack(box):
    if not isinstance(box, list) or len(box) != 8:
        raise ValueError('A subtree must name eight closed intervals')
    k = 0
    for j, (lo, hi) in enumerate(box):
        if not -16384 <= lo <= hi <= 16384:
            raise ValueError('A tree endpoint lies outside the original root')
        k |= (lo + 16384) << (32 * j)
        k |= (hi + 16384) << (32 * j + 16)
    return k

def convert(src):
    out = []
    fragments = 0
    reference = None
    skip = False
    for ln in src.splitlines():
        if skip and ln.strip() != '#print axioms safe':
            if ln and not ln.startswith(' '):
                raise ValueError('Unexpected end of bank chunk before audit')
            continue
        skip = False
        if ln == 'import PN4.BankGlue' or ln == 'import PN4.BankGlueStream':
            out += ['import PN4.KeyScan', 'import PN4.KeyStrict', 'import PN4.KeyRaw']
            continue
        if ln.startswith('private def shape : Shape := '):
            ln = ln.replace('private def', 'private noncomputable def', 1)
        if ln.startswith('def input : Box := '):
            out.append(ln)
            reference = pack(ast.literal_eval(ln.partition(':=')[2].strip()))
            out.append(f'private def inputKey : Nat := {reference}')
            continue
        if ln.startswith(('private def ', 'private noncomputable def ')) and 'Part : Checked := ' in ln:
            if 'strictSlice' in ln:
                raise ValueError('Expected the cross-leaf numeric bank')
            ln = (ln.replace('private def', 'private noncomputable def', 1)
                    .replace('Part : Checked', 'Part : Key.Checked')
                    .replace('BankGlue.append', 'Key.append')
                    .replace('BankGlue.empty', 'Key.empty')
                    .replace('PN4.CrossLeaf.Full.boxSlice', 'Key.strict')
                    .replace('domainSlice ', 'Key.domain ')
                    .replace('capSlice ', 'Key.cap '))
        if ln.strip() == 'theorem safe : BoxSafe input :=':
            if reference is None:
                raise ValueError('Missing input/shape before safe theorem')
            out.extend([
                'theorem safe : BoxSafe input := by',
                '  have eq : StrictFast.unpackBox inputKey = input := by decide +kernel',
                '  rw [←eq]',
                '  exact Key.cover shape inputKey strictPart domainPart capPart',
                '    (by unfold Key.Good; decide +kernel) (by decide +kernel)',
            ])
            fragments += 1
            skip = True
            reference = None
            continue
        out.append(ln)
    if not fragments or skip or reference is not None:
        raise ValueError('Incomplete bank group')
    return '\n'.join(out) + '\n'

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('source', type=Path)
    p.add_argument('destination', type=Path)
    p.add_argument('--count', type=int)
    args = p.parse_args()
    if args.source.resolve() == args.destination.resolve():
        p.error('Use a separate output directory')
    args.destination.mkdir(parents=True, exist_ok=True)
    files = [args.source] if args.source.is_file() else sorted(args.source.glob('BankGroup*.lean'))
    if args.count is not None:
        if args.count <= 0:
            p.error('A positive group count is required')
        files = files[:args.count]
    if not files:
        p.error('No tree groups found')
    for src in files:
        target = args.destination / src.name
        if target.resolve() == src.resolve():
            p.error('Output may not overwrite the original tree')
        target.write_bytes(convert(src.read_text(encoding='utf-8-sig')).encode('utf-8'))
    print(f'Wrote {len(files)} key-based tree group(s)')

if __name__ == '__main__':
    main()
