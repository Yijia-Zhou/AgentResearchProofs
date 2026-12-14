import PN4.KeyScan
import PN4.BankGlueDomain
import PN4.BankGlueCaps

namespace PN4.Key
open Certificate
set_option maxHeartbeats 130000
attribute [local irreducible] BoxSafe StrictFast.unpackBox

def broadcast : Nat → Nat
  | 0 => 0
  | n+1 => 16384+65536*broadcast n

/-- Bad input is represented by a key whose first digit violates Good. -/
def rawKey (offset p : Nat) : Nat :=
  let raw := (p >>> offset)%2^256
  if broadcast 16 ≤ raw then raw-broadcast 16 else 65535

private theorem next_digit (k j : Nat) : digit k (j+1) = digit (k/65536) j := by
  simp only [digit,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,show 16*(j+1)=16+16*j by omega,pow_add]
  rfl

private theorem broadcast_digit (n k : Nat) (h : ∀i,i<n→digit k i≤32768) (i : Nat) (hi : i<n) :
    digit (k+broadcast n) i = digit k i+16384 := by
  induction n generalizing k i with
  | zero => omega
  | succ n ih =>
    have low := h 0 (by omega)
    change k % 65536 ≤ 32768 at low
    cases i with
    | zero =>
      change (k+(16384+65536*broadcast n)) % 65536 = k%65536+16384
      omega
    | succ i =>
      rw [next_digit,next_digit,show (k+broadcast (n+1))/65536 = k/65536+broadcast n by
        change (k+(16384+65536*broadcast n))/65536 = _;omega]
      exact ih _ (fun j hj => next_digit k j ▸ h (j+1) (by omega)) i (by omega)

private theorem digit_mod256 (x : Nat) (j : Fin 16) : digit (x%2^256) j.val = digit x j.val := by
  apply Nat.eq_of_testBit_eq;intro b
  simp only [digit,show base=2^16 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hb : b<16
  · have h : 16*j.val+b<256 := by omega
    simp [hb,h]
  · simp [hb]

theorem raw_digits {offset p} (good : Good (rawKey offset p)) (j : Fin 16) :
    digit (p >>> offset) j.val = digit (rawKey offset p) j.val+16384 := by
  rw [←digit_mod256 (p >>> offset) j]
  generalize hx : (p >>> offset)%2^256 = x at *
  by_cases h : broadcast 16 ≤ x
  · have he : rawKey offset p = x-broadcast 16 := by simp only [rawKey,hx,if_pos h]
    rw [he] at good ⊢
    have eq := broadcast_digit 16 (x-broadcast 16) (fun i hi => good ⟨i,hi⟩) j j.isLt
    simpa [Nat.sub_add_cancel h] using eq
  · have no := good 0
    rw [show rawKey offset p=65535 by simp only [rawKey,hx,if_neg h]] at no
    exact False.elim ((by decide : ¬ digit 65535 0 ≤ 32768) no)

private theorem raw_field (p off j : Nat) :
    digit (p >>> off) j = (p >>> (off+16*j))%65536 := by simp only [digit,Nat.shiftRight_add]

theorem domain_box {p} (h : Good (rawKey 8 p)) :
    StrictFast.unpackBox (rawKey 8 p) = List.ofFn (DomainInt.bounds p) := by
  rw [unpack_eq];apply congrArg List.ofFn;funext j
  have lo := raw_digits h (⟨2*j.val,by omega⟩ : Fin 16)
  have hi := raw_digits h (⟨2*j.val+1,by omega⟩ : Fin 16)
  simp only [raw_field] at lo hi
  rw [show 8+16*(2*j.val)=8+32*j.val by omega] at lo
  rw [show 8+16*(2*j.val+1)=24+32*j.val by omega] at hi
  unfold endpoint DomainInt.bounds
  apply Prod.ext <;> dsimp only <;> omega

theorem cap_box {p} (h : Good (rawKey 56 p)) :
    StrictFast.unpackBox (rawKey 56 p) = List.ofFn (Local.CapBoxes.packedBox p) := by
  rw [unpack_eq];apply congrArg List.ofFn;funext j
  have lo := raw_digits h (⟨2*j.val,by omega⟩ : Fin 16)
  have hi := raw_digits h (⟨2*j.val+1,by omega⟩ : Fin 16)
  simp only [raw_field] at lo hi
  rw [show 56+16*(2*j.val)=56+32*j.val by omega] at lo
  rw [show 56+16*(2*j.val+1)=72+32*j.val by omega] at hi
  unfold endpoint Local.CapBoxes.packedBox Local.CapBoxes.field
  apply Prod.ext <;> dsimp only <;> omega

def domain (src : List Nat) (ok : src.all DomainInt.verify=true) (first count : Nat) : Checked where
  keys := ((src.drop first).take count).map (rawKey 8)
  sound := by
    intro k hk hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
    rw [domain_box hg]
    exact (BankGlue.domainSlice src ok first count).sound _ (List.mem_map.mpr ⟨p,hp,rfl⟩)

def cap (src : List Nat) (ok : src.all (Local.PackedCap.check Local.CapBoxData.rows)=true)
    (first count : Nat) : Checked where
  keys := ((src.drop first).take count).map (rawKey 56)
  sound := by
    intro k hk hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
    rw [cap_box hg]
    exact (BankGlue.capSlice src ok first count).sound _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
end PN4.Key
