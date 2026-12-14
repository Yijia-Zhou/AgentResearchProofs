"""Transcode the nested original DFS byte stream into Lean's breadth-first level encoding.
Reverse conversion uses only the emitted level keys and counts. It must reconstruct
the implicit prefix and every original DFS record byte for byte.
"""
import argparse
from array import array
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
from zlib import decompress

PREFIX = (4,5,3,0,2,4,5,1)
HEADER = 'import PN4.CertificateTopology\n\nnamespace PN4.Certificate.Topology\n'


def transcode(archive, dest):
    packed = archive.read_bytes()
    assert sha256(packed).hexdigest() == 'e33248ff2f133b1eefe4c3523bde6cd5e487a90741ad9257be2c0273f76e9b96'
    with ZipFile(BytesIO(packed)) as z:
        with ZipFile(BytesIO(z.read('PN4_global_certificate.zip'))) as c:
            raw = decompress(c.read('global.tree.z'))
    ends = array('I',[0])*len(raw)
    for i in reversed(range(len(raw))):
        a = raw[i]
        assert a <= 10
        ends[i] = i+1 if a>=8 else ends[ends[i+1]]
    sources = array('I',[0])
    for _ in range(255):
        sources.append(ends[sources[-1]])
    assert ends[sources[-1]] == len(raw)
    levels = [bytes([axis])*(2**h) for h,axis in enumerate(PREFIX)]
    while sources:
        keys = bytearray()
        children = array('I')
        for i in sources:
            a = raw[i]
            keys.append(a)
            if a<8:
                children.append(i+1)
                children.append(ends[i+1])
        levels.append(bytes(keys))
        sources = children

    pos = [0]*len(levels)
    check = bytearray()
    def inverse(d):
        i = pos[d]
        pos[d] += 1
        a = levels[d][i]
        if d>=8:
            check.append(a)
        else:
            assert a==PREFIX[d]
        if a<8:
            inverse(d+1)
            inverse(d+1)
    inverse(0)
    assert check==raw and pos==list(map(len,levels))
    with dest.open('w',encoding='utf8',newline='\n') as f:
        f.write(HEADER)
        for d,level in enumerate(levels):
            n8,n9,n10 = (level.count(t) for t in (8,9,10))
            ns = len(level)-n8-n9-n10
            f.write(f'noncomputable def level{d} : Level := ⟨{ns},{n8},{n9},{n10},[\n')
            for i in range(0,len(level),512):
                chunk = level[i:i+512]
                literal = ''.join('0123456789a'[k] for k in reversed(chunk))
                f.write('  0x'+literal+(',' if i+512<len(level) else ']⟩')+'\n')
        f.write('noncomputable def originalLevels : List Level := [\n  ')
        f.write(','.join('level'+str(d) for d in range(len(levels)))+']\n')
        f.write('set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n')
        for d in range(len(levels)):
            f.write(f'theorem census{d} : payloadOK level{d} = true := by decide +kernel\n')
        f.write('theorem level_shape : valid 1 originalLevels = true := by decide +kernel\n')
        f.write('theorem level_counts : (originalLevels.map Level.stricts).sum = 5387228 ∧\n')
        f.write('    (originalLevels.map Level.domains).sum = 1131134 ∧ (originalLevels.map Level.caps).sum = 66268 := by decide +kernel\n')
        f.write('theorem originalLevels_cover {x : Fin 8 → ℝ} (hx : contains root x) :\n')
        f.write('    ∃ c tag, Located x originalLevels 0 root c tag ∧ contains c x ∧ (tag=8 ∨ tag=9 ∨ tag=10) :=\n')
        f.write('  valid_cover level_shape (by decide) (by decide +kernel) hx\n')
        f.write('#print axioms originalLevels_cover\nend PN4.Certificate.Topology\n')
    print(f'{len(levels)} levels, {len(raw)} original bytes roundtripped exactly.')


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive',type=Path)
    p.add_argument('--out',type=Path,default=Path(__file__).resolve().parents[1]/'PN4/CertificateTopologyData.lean')
    a = p.parse_args()
    transcode(a.archive,a.out)
