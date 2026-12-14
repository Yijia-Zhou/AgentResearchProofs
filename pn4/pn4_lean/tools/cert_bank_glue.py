"""Join three independently kernel-checked record banks to original closed splits.

No leaf score is computed. Each generated module compares three DFS endpoint lists
against slices of the certified batches; a wrong decoder, wrong order or omitted
leaf stops the endpoint equality proof. Use fresh output directories.

Example, in pn4_lean, for a subtree containing full and partial batches:
  python tools/cert_bank_glue.py ../pn4_global_review/PN4_global_independent_review.zip --offset 11 --out <out> --strict-index <csv>

The strict index is a CSV in strict-leaf ordinal order with columns first,count,
module,namespace. Its module must export <namespace>.batch and <namespace>.accepted
in the strict_batch.py --grid format. With an optional api=boxSlice column, the
module instead exports mids, widths and safe : ∀ i : Fin count, BoxSafe (atBox .. i).
Alternatively, --cross-size N uses the cross_bank.py convention of N boxes
per batch (except at EOF). A single --offset writes a SafeCrossStrictNNNNNNN
wrapper. Chunk runs apply the same general soundness theorem inside the chunk
and import the numeric batch directly. Partial indices support pilots. Without
--strict-index the expected module names are <strict-prefix>00000, ... and the
namespace comes from the original DFS byte offset of each batch's first strict
record. The domain and cap banks default to their shipped module names.

--first/--count/--max-leaves enumerate the same cuts as cert_merge.py. To build
the full glue, generate all BankChunk modules with --all, then run cert_merge.py
--all --bank-chunks with the same --max-leaves and destination. The latter emits
only sibling joins above the checked chunks.
Use the same --group-size in both commands to put neighboring proofs into a
single legacy-compatible module. Each parent uses the individual root boxes
and their safety theorems. This preserves the original per-subtree proof size.
"""
import argparse
from array import array
from bisect import bisect_right
import csv
import re
from dataclasses import dataclass
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
from zlib import decompress
from cert_samples import ROOT, half, pair_list

TAGS = ('strict', 'domain', 'cap')
HEX_TAGS = bytes.maketrans(bytes(range(11)), b'0123456789a')
HASH = 'e33248ff2f133b1eefe4c3523bde6cd5e487a90741ad9257be2c0273f76e9b96'


def load_tree(path):
    digest = sha256()
    with path.open('rb') as f:
        for buf in iter(lambda: f.read(1024*1024), b''):
            digest.update(buf)
    if digest.hexdigest() != HASH:
        raise ValueError('Unexpected original review ZIP')
    with ZipFile(path) as outer, ZipFile(BytesIO(outer.read('PN4_global_certificate.zip'))) as inner:
        return decompress(inner.read('global.tree.z'))


class Layout:
    def __init__(self, raw):
        self.raw = raw
        self.end = array('I', [0]) * len(raw)
        for off in reversed(range(len(raw))):
            tag = raw[off]
            if tag > 10:
                raise ValueError(f'Unknown record at {off}')
            self.end[off] = off+1 if tag >= 8 else self.end[self.end[off+1]]
        self.roots = [0]
        for _ in range(256):
            self.roots.append(self.end[self.roots[-1]])
        if self.roots[-1] != len(raw):
            raise ValueError('Incomplete original prefix forest')

    def box(self, off):
        if not 0 <= off < len(self.raw):
            raise ValueError('Record offset out of bounds')
        block = bisect_right(self.roots, off) - 1
        b = ROOT
        for bit in f'{block:08b}':
            axis = max(range(8), key=lambda j:b[j][1]-b[j][0])
            b = half(b, axis, bit=='1')
        cur = self.roots[block]
        while cur != off:
            axis = self.raw[cur]
            right = off >= self.end[cur+1]
            b = half(b, axis, right)
            cur = self.end[cur+1] if right else cur+1
        return b

    def counts(self, lo, hi):
        return [self.raw.count(bytes([t]), lo, hi) for t in (8,9,10)]

    def shape(self, pos):
        tag = self.raw[pos]
        if tag >= 8:
            return '(.leaf .' + TAGS[tag-8] + ')'
        return f'(.split {tag} {self.shape(pos+1)} {self.shape(self.end[pos+1])})'

    def packed_shape(self, pos):
        tags=self.raw[pos:self.end[pos]]
        return f'(BankGlue.unpackShape {len(tags)} 0x{tags.translate(HEX_TAGS).decode("ascii")})'

    def cuts(self, limit):
        def walk(off):
            if (self.end[off]-off+1)//2 <= limit:
                yield off
            else:
                yield from walk(off+1)
                yield from walk(self.end[off+1])
        for off in self.roots[:-1]:
            yield from walk(off)


@dataclass(frozen=True)
class Batch:
    first: int
    count: int
    module: str
    items: str
    ok: str
    widths: str = ""
    sound_import: str = ""


def lean_name(s):
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*",s) is None:
        raise ValueError(f'Invalid Lean declaration or module name: {s!r}')
    return s

class StrictIndex:
    def __init__(self, batches):
        self.batches = sorted(batches, key=lambda b:b.first)
        self.firsts = [b.first for b in self.batches]
        prev = 0
        for b in self.batches:
            for name in (b.module,b.items,b.ok)+((b.widths,) if b.widths else ()):
                lean_name(name)
            if b.first < prev or b.count <= 0:
                raise ValueError('Overlapping or empty strict batch')
            prev = b.first+b.count

    def get(self, ordinal):
        idx = bisect_right(self.firsts, ordinal)-1
        if idx < 0 or ordinal >= self.batches[idx].first+self.batches[idx].count:
            raise ValueError(f'Missing strict batch for ordinal {ordinal}')
        return self.batches[idx]

    @classmethod
    def csv(cls, path):
        with path.open(encoding='utf-8-sig', newline='') as f:
            def entry(r):
                first,count,ns=int(r['first']),int(r['count']),r['namespace']
                api=r.get('api') or 'grid'
                if api=='boxSlice':
                    return Batch(first,count,r['module'],ns+'.mids',ns+'.safe',ns+'.widths')
                if api!='grid': raise ValueError('Unknown strict batch API '+api)
                return Batch(first,count,r['module'],ns+'.batch',ns+'.accepted')
            return cls(entry(r) for r in csv.DictReader(f))

    @classmethod
    def regular(cls, raw, size, prefix):
        rows = []
        off = raw.find(b'\x08')
        first = 0
        while off >= 0:
            start = off
            n = 0
            while n < size and off >= 0:
                n += 1
                off = raw.find(b'\x08', off+1)
            ns = 'PN4.Certificate.StrictBatch'+str(start)
            rows.append(Batch(first,n,f'{prefix}{first//size:05d}',ns+'.batch',ns+'.accepted'))
            first += n
        return cls(rows)


class CrossBatches:
    """Regular ordinal index with lazy generation of the shared semantic adapters."""
    def __init__(self, count, size, directory, model=False, inline=False, group_size=1):
        self.count = count
        self.size = size
        self.directory = directory
        self.model = model
        self.inline = inline
        self.group_size = group_size
        self.written = set()

    def get(self, ordinal):
        if not 0 <= ordinal < self.count:
            raise ValueError(f'Strict ordinal {ordinal} outside the numerical bank')
        first = ordinal // self.size * self.size
        count = min(self.size, self.count-first)
        raw = f'CrossStrict{first:07d}'
        span=self.group_size*self.size
        raw_module=raw if self.group_size==1 else f'CrossFrames{first//span*span:07d}'
        module = 'Safe'+raw
        ns = 'PN4.CrossLeaf.Archive.'+raw
        sound_module, safe = (('CrossLeafModelBankSound','Full.checkModel_safe') if self.model
                              else ('CrossLeafBankSound','WordCode.check_safe'))
        if self.inline:
            # Applying the general lemma needs no per-batch semantic module.
            return Batch(first,count,raw_module,ns+'.mids',
                         f'(PN4.CrossLeaf.{safe} {ns}.numeric)',ns+'.widths','PN4.'+sound_module)
        if first not in self.written:
            doc = [f'import {raw_module}', 'import PN4.'+sound_module,
                   f'namespace {ns}', 'attribute [local irreducible] PN4.BoxSafe',
                   f'theorem safe (i : Fin {count}) : PN4.BoxSafe (PN4.CrossLeaf.Full.atBox {count} mids widths i) :=',
                   f'  PN4.CrossLeaf.{safe} numeric i',
                   '#print axioms safe', f'end {ns}']
            content = ('\n'.join(doc)+'\n').encode('utf-8')
            target = self.directory / (module+'.lean')
            if not target.is_file() or target.read_bytes()!=content:
                target.write_bytes(content)
            self.written.add(first)
        return Batch(first,count,module,ns+'.mids',ns+'.safe',ns+'.widths')


def domain_batch(ordinal, size):
    i = ordinal//size
    name = f'DomainBlock{i:05d}'
    ns = 'PN4.Certificate.Domain.'+name
    return Batch(i*size,size,name,ns+'.records',ns+'.all_ok')


def cap_batch(ordinal, size):
    i = ordinal//size
    ns = 'PN4.Local.CapBoxData'
    return Batch(i*size,size,f'PN4.LocalCapData{i:03d}',f'{ns}.block{i}',f'{ns}.ok{i}')


def slice_expr(kind, first, count, fetch, imports):
    parts = []
    while count:
        batch = fetch(first)
        local = first-batch.first
        length = min(count, batch.count-local)
        if local < 0 or length <= 0:
            raise ValueError('Inconsistent batch index')
        imports.add(batch.module)
        if batch.widths:
            imports.add('PN4.CrossLeafBankShape')
            if batch.sound_import:
                imports.add(batch.sound_import)
            parts.append(f'(PN4.CrossLeaf.Full.boxSlice {batch.count} {batch.items} {batch.widths} {batch.ok} {local} {length})')
        else:
            adapter = {'cap':'Caps','domain':'Domain','strict':'Strict'}[kind]
            imports.add('PN4.BankGlue'+adapter)
            parts.append(f'({kind}Slice {batch.items} {batch.ok} {local} {length})')
        first += length
        count -= length
    if not parts:
        return 'BankGlue.empty'
    result = parts[-1]
    for part in reversed(parts[:-1]):
        result = f'(BankGlue.append {part} {result})'
    return result


class GroupWriter:
    """Keep each numerical goal small while amortizing Windows process startup."""
    def __init__(self, directory, size):
        self.directory = directory
        self.size = size
        self.number = None
        self.imports = set()
        self.bodies = []

    def add(self, index, lines):
        number = index//self.size
        if number != self.number:
            self.flush()
            self.number = number
        pos = 0
        while lines[pos].startswith(('import ', 'public import ')):
            self.imports.add(lines[pos])
            pos += 1
        self.bodies.append('\n'.join(lines[pos:]))

    def flush(self):
        if self.bodies:
            path = self.directory/f'BankGroup{self.number:06d}.lean'
            header = sorted(self.imports)
            path.write_bytes(('\n'.join(header+self.bodies)+'\n').encode('utf-8'))
            self.imports.clear()
            self.bodies.clear()


def emit(layout, off, ranks, counts, fetch, directory, name, module, grouped=None, index=None,
         stream=False, shape_format='term'):
    imports = {'PN4.BankGlueStream' if stream else 'PN4.BankGlue'}
    if shape_format=='packed':
        imports.add('PN4.BankShapePacked')
    shape=layout.packed_shape(off) if shape_format=='packed' else layout.shape(off)
    declaration='private def' if shape_format=='term' else 'private noncomputable def'
    exprs = [slice_expr(kind, pos, size, reader, imports)
             for kind,pos,size,reader in zip(TAGS,ranks,counts,fetch)]
    doc = ['import PN4.Checker'] + ['import '+m for m in sorted(imports)] + [
        f'namespace PN4.BankArchive.{name}', 'open Certificate BankGlue',
        'attribute [local irreducible] BoxSafe',
        'set_option maxRecDepth 65536', 'set_option maxHeartbeats 0',
        f'/- Original byte {off}; DFS class starts {ranks}; lengths {counts}. -/',
        f'def input : Box := {pair_list(layout.box(off))}',
        f'{declaration} shape : Shape := {shape}']
    for kind, expr in zip(TAGS,exprs):
        doc.append(f'{declaration} {kind}Part : Checked := {expr}')
    doc.append('theorem safe : BoxSafe input :=')
    if stream:
        doc.append('  checked_cover_stream shape strictPart domainPart capPart (by decide +kernel) (by decide +kernel)')
    else:
        doc.extend(['  checked_cover shape strictPart domainPart capPart (by decide +kernel)',
                    '    (by decide +kernel) (by decide +kernel) (by decide +kernel)'])
    doc.extend(['#print axioms safe',f'end PN4.BankArchive.{name}'])
    if grouped is None:
        (directory/(module+'.lean')).write_bytes(('\n'.join(doc)+'\n').encode('utf-8'))
    else:
        grouped.add(index,doc)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive',type=Path)
    scope=p.add_mutually_exclusive_group(required=True)
    scope.add_argument('--offset',type=int);scope.add_argument('--first',type=int)
    scope.add_argument('--all',action='store_true')
    p.add_argument('--count',type=int,default=1);p.add_argument('--max-leaves',type=int,default=64)
    p.add_argument('--stream',action='store_true',help='consume the three certified box lists in one traversal')
    p.add_argument('--shape-format',choices=('term','noncomputable','packed'),default='term',
        help='use the original Shape term, suppress its executable code, or decode the original preorder nibbles')
    p.add_argument('--group-size',type=int,default=1,
        help='Compile neighboring chunk proofs in one module; use the same size for cert_merge.py')
    p.add_argument('--out',type=Path,required=True)
    strict_source=p.add_mutually_exclusive_group()
    strict_source.add_argument('--strict-index',type=Path)
    strict_source.add_argument('--cross-size',type=int,
        help='Strict batches from cross_bank.py using this batch size, starting at ordinal zero')
    p.add_argument('--strict-size',type=int,default=1024)
    p.add_argument('--strict-prefix',default='StrictGrid')
    p.add_argument('--cross-model',action='store_true',help='consume cross_bank.py --model strict frames')
    p.add_argument('--cross-group-size',type=int,default=1,help='strict frames per raw numeric module')
    p.add_argument('--domain-size',type=int,default=2048);p.add_argument('--cap-size',type=int,default=1024)
    a=p.parse_args()
    if min(a.count,a.max_leaves,a.strict_size,a.domain_size,a.cap_size,a.group_size)<1 or (a.first is not None and a.first<0):
        p.error('Positive sizes and a nonnegative first chunk are required')
    if a.group_size>1 and a.offset is not None:
        p.error('--group-size requires --all or a chunk interval')
    if a.first is not None and (a.first%a.group_size or a.count%a.group_size):
        p.error('A chunk interval must start and end on group boundaries')
    if a.cross_size is not None and a.cross_size<=0:
        p.error('--cross-size must be positive')
    if a.cross_model and a.cross_size is None:
        p.error('--cross-model requires --cross-size')
    if a.cross_group_size<1 or (a.cross_group_size>1 and a.cross_size is None):
        p.error('positive --cross-group-size requires --cross-size')
    layout=Layout(load_tree(a.archive))
    strict=None
    def get_strict(ordinal):
        nonlocal strict
        if strict is None:
            if a.cross_size is not None:
                strict=CrossBatches(layout.raw.count(b'\x08'),a.cross_size,a.out,a.cross_model,
                                    a.offset is None,a.cross_group_size)
            elif a.strict_index:
                strict=StrictIndex.csv(a.strict_index)
            else:
                strict=StrictIndex.regular(layout.raw,a.strict_size,a.strict_prefix)
        return strict.get(ordinal)
    fetch=[get_strict,lambda i:domain_batch(i,a.domain_size),lambda i:cap_batch(i,a.cap_size)]
    a.out.mkdir(exist_ok=True,parents=True)
    if a.offset is not None:
        off=a.offset
        if not 0<=off<len(layout.raw):p.error('Offset out of range')
        name=f'Node{off}';counts=layout.counts(off,layout.end[off])
        emit(layout,off,layout.counts(0,off),counts,fetch,a.out,name,'Bank'+name,
             stream=a.stream,shape_format=a.shape_format)
        print(f'Bank{name}.lean: {counts} strict/domain/cap leaves.')
        return
    start=0 if a.all else a.first
    grouped=GroupWriter(a.out,a.group_size) if a.group_size>1 else None
    written=0;ranks=[0,0,0]
    for index,off in enumerate(layout.cuts(a.max_leaves)):
        if not a.all and index>=start+a.count: break
        counts=layout.counts(off,layout.end[off])
        if index>=start:
            emit(layout,off,ranks,counts,fetch,a.out,f'Chunk{index}',f'BankChunk{index:06d}',grouped,index,
                 a.stream,a.shape_format)
            written+=1
        ranks=[v+n for v,n in zip(ranks,counts)]
    if grouped is not None:
        grouped.flush()
    if a.all and ranks != [5387228,1131134,66268]:
        raise ValueError('Incomplete original leaf census')
    if not a.all and written!=a.count:
        raise ValueError(f'Requested {a.count} chunks, found {written}')
    print(f'Generated {written} bank subtree proof(s) in {(written+a.group_size-1)//a.group_size} module(s).')


if __name__=='__main__':
    main()

