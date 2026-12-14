import PN4.CrossLeafSigned
import Mathlib.Tactic

namespace PN4.CrossLeaf.Full
set_option maxHeartbeats 500000

def res96 (x : Int) : Nat := (x % (modulus:Int)).toNat
def word96 {n} (f : Fin n → Int) : Nat := pack (fun i => res96 (f i))

theorem res96_cast (x : Int) : (res96 x : Int) = x%(modulus:Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
theorem res96_lt (x : Int) : res96 x < modulus := by
  have h : (res96 x:Int) < modulus := by rw [res96_cast]; exact Int.emod_lt_of_pos _ (by decide)
  exact_mod_cast h
theorem res96_nat (a : Nat) : res96 (a:Int) = a%modulus := by
  unfold res96; rw [←Int.natCast_emod]; rfl
theorem direct_word {n} (f : Fin n → Nat) (hf : ∀ i, f i < modulus) :
    pack f = word96 (fun i => (f i:Int)) := by
  unfold word96; simp only [res96_nat,Nat.mod_eq_of_lt (hf _)]

private theorem res96_sub (x y : Int) :
    (modulus + res96 x - res96 y) % modulus = res96 (x-y) := by
  apply Int.ofNat_inj.mp
  have h : res96 y ≤ modulus+res96 x := (res96_lt y).le.trans (Nat.le_add_right ..)
  rw [Int.natCast_emod,Int.natCast_sub h,Int.natCast_add,res96_cast,res96_cast,res96_cast]
  rw [add_sub_assoc,Int.add_emod_left,Int.emod_sub_emod,Int.sub_emod_emod]

private theorem res96_scale (c : Nat) (x : Int) :
    (c * res96 x)%modulus = res96 ((c:Int)*x) := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_mul,res96_cast,res96_cast,Int.mul_emod,Int.emod_emod,←Int.mul_emod]

theorem word96_sub {n} (f g : Fin n → Int) :
    sub (ops n) (word96 f) (word96 g) = word96 (fun i => f i-g i) := by
  unfold word96
  rw [sub_pack _ _ (fun _ => res96_lt _) (fun _ => res96_lt _)]
  simp only [res96_sub]

theorem word96_shl {n} (f : Fin n → Int) (k : Nat) (hk : k ≤ 96) :
    shl (ops n) (word96 f) k = word96 (fun i => (2:Int)^k*f i) := by
  unfold word96
  rw [shl_pack _ (fun i => (res96_lt _).trans (by decide)) _ hk]
  apply congrArg (fun z : Fin n → Nat => pack z)
  funext i
  rw [←Nat.mul_mod_mul_right,←pow_add,Nat.sub_add_cancel hk,Nat.mul_comm (res96 (f i))]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using res96_scale (2^k) (f i)

theorem mask_eq (n : Nat) : (ops n).mask = (2^96-1)*(ops n).one := by rfl

theorem word96_scale {n} (c : Nat) (hc : c < 2^32) (f : Fin n → Int) :
    (c*word96 f &&& (ops n).mask) = word96 (fun i => (c:Int)*f i) := by
  unfold word96
  rw [←pack_scale,mask_eq,mask_pack _ _ 96 (by decide)]
  · simp only [res96_scale]
  · intro i
    exact (Nat.mul_le_mul_left c (res96_lt _).le).trans_lt
      ((Nat.mul_lt_mul_of_pos_right hc (by decide : 0<modulus)).trans_le (by decide : 2^32*modulus ≤ radix))
theorem absCell_res96 (z : Int) (hz : |z| < 2^95) : absCell (res96 z) = z.natAbs := by
  have he := res96_cast z
  have hr := res96_lt z
  rw [abs_lt] at hz
  unfold absCell
  by_cases h : 0 ≤ z
  · have eq := Int.emod_eq_of_lt h (show z < (modulus:Int) by norm_num [modulus] at *;omega)
    rw [eq] at he
    rw [if_pos (by norm_num [modulus] at *;omega)]
    apply Int.ofNat_inj.mp
    rwa [Int.natCast_natAbs,abs_of_nonneg h]
  · have h₁ : 0 ≤ z+(modulus:Int) := by norm_num [modulus] at *; omega
    have h₂ : z+(modulus:Int)<modulus := by omega
    have eq := Int.emod_eq_of_lt h₁ h₂
    rw [Int.add_emod_right] at eq
    rw [eq] at he
    rw [if_neg (by norm_num [modulus] at *;omega)]
    apply Int.ofNat_inj.mp
    rw [Int.natCast_sub hr.le,Int.natCast_natAbs,abs_of_neg (by omega : z<0),he]
    ring

theorem word96_abs {n} (f : Fin n → Int) (hf : ∀ i, |f i| < 2^95) :
    absolute (ops n) (word96 f) = pack (fun i => (f i).natAbs) := by
  rw [word96,absolute_pack _ (fun i => res96_lt _)]
  simp only [absCell_res96 _ (hf _)]

theorem slot_congr {n} {f g : Fin n → Nat} (h : pack f=pack g)
    (hf : ∀ i, f i<radix) (hg : ∀ i, g i<radix) (i : Fin n) : f i=g i := by
  have H := congrArg (fun z => slot z i.val) h
  simpa only [slot_pack _ hf,slot_pack _ hg,dif_pos i.isLt] using H

/-- If the packed final test accepts, each exact signed integer is strictly positive.
The magnitude bound is essential: it rules out a negative wrap into bit range 0..94. -/
theorem positive_of_finish_sign {n} (f : Fin n → Int) (hf : ∀ i, |f i| < 2^95)
    (hge : ge (ops n) (word96 f) (ops n).one = (ops n).one)
    (hs : sign (ops n) (word96 f) = 0) (i : Fin n) : 0 < f i := by
  have hz : pack (fun _ : Fin n => 0) = 0 := pack_zero n
  rw [ops_one,copies,word96,ge_pack _ _ (fun _ => res96_lt _) (fun _ => by decide)] at hge
  rw [word96,sign_pack _ (fun _ => (res96_lt _).trans (by decide)),←hz] at hs
  have ge := slot_congr hge (fun j => by split <;> decide) (fun _ => by decide) i
  have sg := slot_congr hs (fun _ => (Nat.mod_lt _ (by decide : 0<2)).trans (by decide)) (fun _ => by decide) i
  have h₁ : 1 ≤ res96 (f i) := by split at ge <;> omega
  rw [Nat.shiftRight_eq_div_pow] at sg
  have hr := res96_lt (f i)
  have he := res96_cast (f i)
  have hh := abs_lt.mp (hf i)
  norm_num [modulus] at sg hr he hh
  omega

end PN4.CrossLeaf.Full
