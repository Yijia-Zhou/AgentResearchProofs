"""Generate the closed-box joins above the independent ProofTree chunks.
The final module can elaborate only when every child supplies a checked BoxSafe
at exactly the required endpoints. --sample generates a real join of two chunks.
"""
import argparse
from bisect import bisect_left
from pathlib import Path
from cert_prooftree import Archive, ROOT, half, pair_list


def generate(archive, out, sample):
    archive = Archive(archive, 64)
    out.mkdir(parents=True, exist_ok=True)
    chunks = {offset: k for k, (offset, _, _) in enumerate(archive.chunks)}
    module = '.'.join(out.relative_to(Path.cwd()).parts)
    joins = []
    sample_node = None

    def chunk_name(index):
        return f'{module}.Chunk{index:06d}', f'PN4.Archive.Chunk{index}.safe'

    def explicit(offset, box):
        nonlocal sample_node
        if offset in chunks:
            return chunk_name(chunks[offset])
        axis = archive.raw[offset]
        assert axis < 8
        right = archive.ends[offset + 1]
        if offset + 1 in chunks and right in chunks and sample_node is None:
            sample_node = offset, box, chunks[offset + 1], chunks[right]
        a = explicit(offset + 1, half(box, axis, False))
        b = explicit(right, half(box, axis, True))
        return join('node' + str(offset), box, axis, a, b)

    def join(key, box, axis, a, b):
        joins.append((key, box, axis, a, b))
        return None, 'PN4.Archive.' + key

    def prefix(depth, block, box):
        if depth == 8:
            return explicit(archive.starts[block], box)
        axis = max(range(8), key=lambda j: box[j][1]-box[j][0])
        left = prefix(depth + 1, 2 * block, half(box, axis, False))
        right = prefix(depth + 1, 2 * block + 1, half(box, axis, True))
        return join(f'prefix{depth}_{block}', box, axis, left, right)

    top = prefix(0, 0, ROOT)
    if sample:
        offset, _, left, right = sample_node
        for i in (left, right):
            archive.module(i, out / f'Chunk{i:06d}.lean')
        joins = [next(row for row in joins if row[0] == 'node' + str(offset))]
    # Group many adjacency proofs in one file to limit package and file overhead.
    owners = {}
    for block, start in enumerate(range(0, len(joins), 128)):
        name = 'SampleJoin' if sample else f'Join{block:06d}'
        imports = {'PN4.Global'}
        body = []
        for key, box, axis, left, right in joins[start:start+128]:
            for mod, theorem in (left, right):
                parent = mod or owners[theorem]
                if parent != module + '.' + name:
                    imports.add(parent)
            body += [f'theorem {key} : BoxSafe {pair_list(box)} :=',
                     f'  split_safe (by decide +kernel) {axis} {left[1]} {right[1]}']
            owners['PN4.Archive.' + key] = module + '.' + name
        lines = ['import ' + mod for mod in sorted(imports)] + [
            'namespace PN4.Archive', 'attribute [local irreducible] BoxSafe', *body]
        if sample:
            lines.append('#print axioms ' + joins[0][0])
        lines += ['end PN4.Archive', '']
        (out / (name + '.lean')).write_text('\n'.join(lines), encoding='utf-8')
    if sample:
        print('Real split at offset', offset, 'joins chunks', left if isinstance(left,int) else sample_node[2], sample_node[3])
        return
    (out / 'Theorem.lean').write_text(f'''import {owners[top[1]]}
namespace PN4
theorem global_bound : GlobalBound := (safe_global {top[1]}).1
theorem equality_classification : EqualityClassification := (safe_global {top[1]}).2.1
theorem equality_count : EqualityCount := (safe_global {top[1]}).2.2
#print axioms global_bound
#print axioms equality_classification
#print axioms equality_count
end PN4
''', encoding='utf-8')
    print(len(joins), 'binary joins for', len(chunks), 'chunks')

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive', type=Path)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--sample', action='store_true')
    args = p.parse_args()
    generate(args.archive, args.out.resolve(), args.sample)
