"""Stream the review tree and emit independently kernel-checkable geometric leaf batches.
Regenerate any interval of terminal ordinals without using previous .oleans or receipts.
"""
from argparse import ArgumentParser
from pathlib import Path
from io import BytesIO
from hashlib import sha256
from zipfile import ZipFile
from zlib import decompress
from cert_samples import ROOT


def records(archive):
    data=archive.read_bytes()
    assert sha256(data).hexdigest()=='e33248ff2f133b1eefe4c3523bde6cd5e487a90741ad9257be2c0273f76e9b96'
    with ZipFile(BytesIO(data)) as z:
        ev=decompress(z.read('evidence/leaf.bin.z'))
        with ZipFile(BytesIO(z.read('PN4_global_certificate.zip'))) as inner:
            tree=decompress(inner.read('global.tree.z'))
    offset=ordinal=0
    box=ROOT.copy()
    def visit(prefix):
        nonlocal offset,ordinal
        at=offset
        if prefix:
            tag=max(range(8),key=lambda j:box[j][1]-box[j][0])
        else:
            tag=tree[offset]
            offset+=1
        if tag<8:
            a,b=box[tag]
            m=(a+b)//2
            assert (b-a)%4==0
            box[tag]=(a,m)
            yield from visit(max(0,prefix-1))
            box[tag]=(m,b)
            yield from visit(max(0,prefix-1))
            box[tag]=(a,b)
        else:
            why=ev[9*ordinal]
            ordinal+=1
            if tag==9:
                assert 1<=why<=34
                packed=(at<<264)+why
                for j,(a,b) in enumerate(box):
                    packed+=((a+32768)+((b+32768)<<16))<<(8+32*j)
                yield packed
    yield from visit(8)
    assert offset==len(tree) and 9*ordinal==len(ev)


def emit(dest,block,rows,fast=False):
    name=f'DomainBlock{block:05d}'
    text=['import PN4.CertificateDomainPacked','namespace PN4.Certificate.Domain.'+name,
          'set_option maxRecDepth 100000','set_option maxHeartbeats 0', 'def records : List Nat := [',
          ',\n'.join(f'0x{p:x}' for p in rows)+']',
          'theorem all_ok : records.all verifyPacked = true := by decide +kernel',
          'theorem excluded {p : Nat} (hp : p ∈ records) {x : Fin 8 → ℝ}',
          '    (hx : contains (List.ofFn (packedBounds p)) x) : ¬ Eligible x :=',
          '  packed_excludes (List.all_eq_true.mp all_ok p hp) hx',
          '#print axioms excluded','end PN4.Certificate.Domain.'+name]
    if fast:
        text[0]='import PN4.CertificateDomainInt'
        text=text[:6]+[
             'theorem all_ok : records.all PN4.DomainInt.verify = true := by decide +kernel',
             '#print axioms all_ok','end PN4.Certificate.Domain.'+name]
    (dest/(name+'.lean')).write_bytes(('\n'.join(text)+'\n').encode('utf8'))


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('archive',type=Path);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--block-size',type=int,default=2048);p.add_argument('--first',type=int,default=0)
    p.add_argument('--count',type=int,default=None)
    p.add_argument('--fast',action='store_true')
    a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    if a.first<0 or a.block_size<1 or (a.count is not None and a.count<1):
        p.error('invalid batch range')
    n=0
    buf=[]
    written=0
    for word in records(a.archive):
        block=n//a.block_size
        if a.count is not None and block>=a.first+a.count:
            break
        if block>=a.first:
            buf.append(word)
            if len(buf)==a.block_size:
                emit(a.out,block,buf,a.fast);written+=len(buf);buf=[]
        n+=1
    if buf:
        emit(a.out,(n-1)//a.block_size,buf,a.fast);written+=len(buf)
    if a.count is None: assert n==1131134
    print(f'{written} original domain leaves emitted; scanned {n}.')
