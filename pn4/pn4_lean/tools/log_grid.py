"""Pack the 262144 independent-review log weights into 24-bit fields.
The proof checks the actual rational Taylor bounds for every weight."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import struct
from cert_prooftree import weight

def generate(out):
    values=[weight(i) for i in range(1,262145)]
    assert all(0<=w<2**24 for w in values)
    digest=sha256(b''.join(struct.pack('<i',v) for v in values)).hexdigest()
    print('SHA-256 of signed 32-bit little-endian weights:',digest)
    words=[sum(w<<(24*j) for j,w in enumerate(values[s:s+128])) for s in range(0,len(values),128)]
    for b in range(128):
        text=['import PN4.LogGridCore','namespace PN4.LogGrid','set_option maxRecDepth 100000','set_option maxHeartbeats 0',
              f'def words{b} : Array Nat := #[',',\n'.join(f'0x{w:x}' for w in words[16*b:16*b+16])+']',
              f'theorem check{b} : blockCheck {1+2048*b} words{b} = true := by decide +kernel','end PN4.LogGrid']
        (out/f'LogGridData{b:03}.lean').write_text('\n'.join(text)+'\n',encoding='utf8')
    # Two-level dispatch gives each finite lookup a short reduction path.
    for g in range(8):
        text=[f'import PN4.LogGridData{b:03}' for b in range(16*g,16*g+16)]
        text+=['namespace PN4.LogGrid',f'def group{g} : Nat → Array Nat']
        text += [f'  | {j} => words{16*g+j}' for j in range(16)]+['  | _ => #[]']
        # Each group exports a table function alone. Its 16 checked branches
        # are collected in the final mathlib module.
        text+=['end PN4.LogGrid']
        (out/f'LogGridGroup{g}.lean').write_text('\n'.join(text)+'\n',encoding='utf8')
    text=[f'import PN4.LogGridGroup{g}' for g in range(8)]+['namespace PN4.LogGrid',
          'set_option maxRecDepth 100000','set_option maxHeartbeats 0',
          'def group : Nat → Nat → Array Nat']+[f'  | {g} => group{g}' for g in range(8)]+['  | _ => fun _ => #[]',
          'def lookup (ix : Nat) : Int :=','  let n := ix-1','  valueAt (group (n/32768) ((n/2048)%16)) (n%2048)']
    (out/'LogGridLookup.lean').write_text('\n'.join(text+['theorem lookup_nonneg (ix : Nat) : 0 ≤ lookup ix := Int.ofNat_zero_le _','end PN4.LogGrid'])+'\n',encoding='utf8')
    text=['import PN4.LogGridSpec','import PN4.LogGridLookup','namespace PN4.LogGrid','set_option maxHeartbeats 0','set_option maxRecDepth 100000']
    for g in range(8):
        text += [f'private theorem G{g} (j : Fin 16) : blockCheck (1+2048*({16*g}+j.val)) (group{g} j.val) = true := by','  fin_cases j']
        text += [f'  · exact check{16*g+j}' for j in range(16)]
    text += ['private theorem group_ok (g : Fin 8) (j : Fin 16) : blockCheck (1+2048*(16*g.val+j.val)) (group g.val j.val) = true := by',
             '  fin_cases g']+[f'  · exact G{g} j' for g in range(8)]
    text += ['attribute [local irreducible] group PN4.Certificate.logCalibrated',
        '/-- One-based lookup of the exact full independent log table. -/',
        'theorem lookup_calibrated (ix : Nat) (lo : 1 ≤ ix) (hi : ix ≤ 262144) :',
        '    PN4.Certificate.logCalibrated ⟨ix,lookup ix⟩ = true := by',
        '  exact calibrated_of_blocks group group_ok ix lo hi',
        '#print axioms lookup_calibrated','end PN4.LogGrid']
    (out/'LogGridTable.lean').write_text('\n'.join(text)+'\n',encoding='utf8')

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('out',type=Path)
    generate(p.parse_args().out)



