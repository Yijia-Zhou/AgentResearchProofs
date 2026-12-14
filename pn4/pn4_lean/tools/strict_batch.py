"""Generate resumable strict-leaf batches from the authenticated source tree.

The cursor is a byte offset into the decoded tree. A run writes up to --count
consecutive strict leaves starting there. Its final line gives the next cursor.
The default module verifies numerical tests only. Passing --logs also checks
each distinct (index,value) in this batch, and derives physical strict entropy.
"""
import argparse
from pathlib import Path
import re
from cert_prooftree import Archive, weights


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('module', type=Path)
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--count', type=int, default=64)
    parser.add_argument('--logs', action='store_true')
    parser.add_argument('--integer', action='store_true')
    parser.add_argument('--std', action='store_true', help='Check the pure Std integer implementation')
    parser.add_argument('--packed', action='store_true', help='Check 16-bit endpoints and 43-bit weights in pure Std')
    parser.add_argument('--grid', action='store_true', help='Use the shared authenticated table and pack only coordinates')
    parser.add_argument('--grid-module', default='PN4.LogGridLookup')
    parser.add_argument('--grid-word', action='store_true', help='Store the full batch as one 256n-bit natural')
    args = parser.parse_args()
    if args.grid_word:
        args.grid = True
    review = Archive(args.archive, 64)
    if not 0 <= args.start < len(review.raw) or args.count < 1:
        parser.error('Invalid source offset or count')
    cursor = args.start
    entries = []
    distinct = {}
    while len(entries) < args.count:
        offset = review.raw.find(bytes([8]), cursor)
        if offset < 0:
            break
        _, box = review.locate(offset)
        row = '' if args.grid else weights(review.rows, box)
        for pair in re.findall(r'⟨(\d+),(\d+)⟩', row):
            distinct[pair] = True
        entries.append((offset, box, row))
        cursor = offset + 1
    if not entries:
        raise SystemExit('No more strict leaves')
    name = f'StrictBatch{entries[0][0]}'
    source = ['import PN4.EqualityChecker', f'namespace PN4.Certificate.{name}',
              'set_option maxRecDepth 65536', 'set_option maxHeartbeats 0',
              'def batch : List (Nat × Box × List Weight) := [']
    source += [f'  ({offset}, {box}, {row})'+(',' if k+1<len(entries) else ']')
               for k,(offset,box,row) in enumerate(entries)]
    source += ['theorem accepted : batch.all (fun v => strictCheck v.2.1 v.2.2) = true := by decide +kernel',
               '#print axioms accepted']
    if args.logs:
        source += ['def dictionary : List (Int × Int) := ['+
                   ','.join(f'({i},{w})' for i,w in sorted(distinct))+']',
                   'def calibratePair (p : Int × Int) := logCalibrated ⟨p.1,p.2⟩',
                   'theorem logs : dictionary.all calibratePair = true := by decide +kernel',
                   'theorem present : batch.all (fun e => e.2.2.all (fun w => dictionary.contains (w.index,w.value))) = true := by decide +kernel',
                   'theorem box_strict {e} (h : e ∈ batch) {x : Fin 8 → ℝ} (hx : contains e.2.1 x) :',
                   '    V5 < S (normalized (fun j => chart x j/16384)) := by',
                   '  apply strictCheck_sound (List.all_eq_true.mp accepted e h) _ x hx',
                   '  intro w hw',
                   '  exact List.all_eq_true.mp logs _ (List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp present e h) w hw))',
                   '#print axioms box_strict']
    if args.integer:
        source[0] = 'import PN4.EqualityInteger'
        index = next(k for k, text in enumerate(source) if text.startswith('theorem accepted'))
        source[index:index+1] = ['theorem integerAccepted : batch.all (fun v => strictIntegerCheck v.2.1 v.2.2) = true := by decide +kernel',
                                'theorem accepted : batch.all (fun v => strictCheck v.2.1 v.2.2) = true := by',
                                '  simpa only [strictIntegerCheck_eq] using integerAccepted']
    if args.std:
        if args.logs or args.integer:
            parser.error('--std uses a separate import, select it alone')
        source[0] = 'import PN4.EqualityFastCore'
        source = [line.replace('strictCheck v.2.1 v.2.2', 'PN4.StrictFast.check v.2.1 v.2.2') for line in source]
    if args.packed:
        if args.logs or args.integer or args.std:
            parser.error('--packed uses the Std checker, select it alone')
        source = ['import PN4.EqualityPacked', f'namespace PN4.Certificate.{name}',
                  'set_option maxRecDepth 65536','set_option maxHeartbeats 0',
                  'def batch : List (Nat × Nat) := [']
        for k,(offset,box,row) in enumerate(entries):
            box_key = 0
            for j,(lo,hi) in enumerate(box):
                if not (-16384 <= lo <= hi <= 16384):
                    raise ValueError((offset,box))
                box_key |= (lo+16384) << (32*j)
                box_key |= (hi+16384) << (32*j+16)
            ws = [(int(i),int(w)) for i,w in re.findall(r'⟨(\d+),(\d+)⟩', row)]
            if len(ws)!=30 or any(not (0<i<524288 and 0<=w<16777216) for i,w in ws):
                raise ValueError((offset,ws))
            weight_key = sum((i | (w << 19)) << (43*j) for j,(i,w) in enumerate(ws))
            source.append(f'  (0x{box_key:x}, 0x{weight_key:x})' + (',' if k+1<len(entries) else ']'))
        source.extend(['theorem accepted : batch.all PN4.StrictFast.packedCheck = true := by decide +kernel',
                       '#print axioms accepted'])
    if args.grid:
        if args.logs or args.integer or args.std or args.packed:
            parser.error('--grid includes only packed boxes and the shared table')
        source = ['import PN4.EqualityGridCore', 'import '+args.grid_module,
                  f'namespace PN4.Certificate.{name}', 'set_option maxRecDepth 65536',
                  'set_option maxHeartbeats 0', 'def batch : List Nat := [']
        for k,(offset,box,row) in enumerate(entries):
            key = sum(((lo+16384) | ((hi+16384) << 16)) << (32*j)
                      for j,(lo,hi) in enumerate(box))
            source.append(f'  0x{key:x}' + (',' if k+1<len(entries) else ']'))
        if args.grid_word:
            packed = 0
            for k,(_,box,_) in enumerate(entries):
                key = sum(((lo+16384) | ((hi+16384)<<16)) << (32*j) for j,(lo,hi) in enumerate(box))
                packed |= key << (256*k)
            source = source[:5] + [f'def word : Nat := 0x{packed:x}',
                                  f'def batch := (List.range {len(entries)}).map fun k => (word >>> (256*k)) % (2^256)']
        source.extend(['theorem accepted : batch.all (fun q => PN4.StrictFast.gridCheck PN4.LogGrid.lookup (PN4.StrictFast.unpackBox q)) = true := by decide +kernel',
                       '#print axioms accepted'])
    source.append(f'end PN4.Certificate.{name}')
    args.module.parent.mkdir(parents=True, exist_ok=True)
    args.module.write_text('\n'.join(source)+'\n',encoding='utf-8')
    print(f'{len(entries)} strict leaves, offsets {entries[0][0]}..{entries[-1][0]}, '
          f'{len(distinct)} distinct weights. Next cursor {cursor}.')


if __name__ == '__main__':
    main()





