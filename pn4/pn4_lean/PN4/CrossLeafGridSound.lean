import PN4.CrossLeafGridCore
import PN4.CrossLeafDigits
import PN4.Certificate

namespace PN4.CrossLeaf
set_option maxHeartbeats 650000
attribute [local irreducible] pack

private theorem grid_pack_sub {n} (a b : Fin n → Nat) (h : ∀ j, b j ≤ a j) :
    pack a-pack b = pack (fun j => a j-b j) := by
  have e : pack (fun j => a j-b j)+pack b = pack a := by
    rw [←pack_add]
    congr 1
    funext j
    exact Nat.sub_add_cancel (h j)
  omega

private theorem guard_bit (r t : Nat) (hr : r < modulus) (ht : t < modulus) :
    ((modulus+r-t) >>> 96) % 2 = if t ≤ r then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  by_cases h : t ≤ r
  · rw [if_pos h]
    have e : modulus+r-t = (r-t)+modulus := by omega
    rw [e,Nat.add_div_right _ (by decide : 0 < modulus),
      Nat.div_eq_of_lt ((Nat.sub_le r t).trans_lt hr)] <;> decide
  · rw [if_neg h]
    have low : modulus+r-t < modulus := by omega
    rw [Nat.div_eq_of_lt low] <;> rfl

private theorem guard_width {n} :
    copies n 1 <<< 96 = pack (fun _ : Fin n => modulus) := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm]
  simpa only [copies,Nat.mul_one] using (pack_scale modulus (fun _ : Fin n => 1)).symm

private theorem guarded_flags {n} (r t : Fin n → Nat)
    (hr : ∀ j, r j < modulus) (ht : ∀ j, t j < modulus) :
    (((copies n 1 <<< 96) + pack r - pack t) >>> 96) &&& copies n 1 =
      pack (fun j => if t j ≤ r j then 1 else 0) := by
  let a : Fin n → Nat := fun j => modulus + r j - t j
  have spacious (i : Fin n) : t i ≤ modulus+r i :=
    (ht i).le.trans (Nat.le_add_right ..)
  have form : (copies n 1 <<< 96) + pack r - pack t = pack a := by
    rw [guard_width,←pack_add]
    exact grid_pack_sub (fun i => modulus+r i) t spacious
  have small (i : Fin n) : a i < radix :=
    (Nat.sub_le _ _).trans_lt ((Nat.add_lt_add_left (hr i) modulus).trans_le
      (by decide : modulus+modulus ≤ radix))
  rw [form]
  change flags n (pack a) 96 = _
  rw [flags_pack a small 96 (by decide)]
  apply congrArg (fun f : Fin n → Nat => pack f)
  funext j
  exact guard_bit _ _ (hr j) (ht j)

private theorem selected_threshold {n} (r t : Fin n → Nat) (ht : ∀ j, t j < modulus) :
    pack t &&& spread (pack (fun j => if t j ≤ r j then 1 else 0)) =
      pack (fun j => if t j ≤ r j then t j else 0) := by
  let f : Fin n → Nat := fun j => if t j ≤ r j then 1 else 0
  have hm (j : Fin n) : (modulus-1)*f j < radix := by
    dsimp [f]; split <;> norm_num [modulus,radix]
  change pack t &&& spread (pack f) = _
  rw [spread_pack,pack_and _ _ (fun j => (ht j).trans (by decide : modulus < radix)) hm]
  congr 1
  funext j
  by_cases h : t j ≤ r j
  · simp only [f,h,ite_true,Nat.mul_one]
    exact (Nat.and_two_pow_sub_one_eq_mod (t j) 96).trans (Nat.mod_eq_of_lt (ht j))
  · simp [f,h]

private def scalarGridSteps (den : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,r =>
    if 2^k*den ≤ r then 2^k+scalarGridSteps den k (r-2^k*den)
    else scalarGridSteps den k r

private theorem gridSteps_pack {n} (den : Fin n → Nat) (k : Nat) (r : Fin n → Nat)
    (hd : ∀ j, 2^k * den j < modulus) (hr : ∀ j, r j < modulus) :
    gridSteps (copies n 1) (copies n 1 <<< 96) (pack den) k (pack r) =
      pack (fun j => scalarGridSteps (den j) k (r j)) := by
  induction k generalizing r with
  | zero => exact (pack_zero n).symm
  | succ k ih =>
    let t : Fin n → Nat := fun j => 2^k*den j
    let f : Fin n → Nat := fun j => if t j ≤ r j then 1 else 0
    let u : Fin n → Nat := fun j => if t j ≤ r j then t j else 0
    have ht (j) : t j < modulus := by
      have h := hd j
      rw [pow_succ',Nat.mul_assoc] at h
      dsimp [t]; omega
    have hu (j) : u j ≤ r j := by dsimp [u]; split <;> omega
    have thresh : pack den <<< k = pack t := by
      rw [Nat.shiftLeft_eq,Nat.mul_comm]
      exact (pack_scale (2^k) den).symm
    have flag : ((((copies n 1 <<< 96)+pack r-pack t) >>> 96) &&& copies n 1) = pack f :=
      guarded_flags r t hr ht
    have mask : pack t &&& spread (pack f) = pack u := selected_threshold r t ht
    have rem' := grid_pack_sub r u hu
    simp only [gridSteps,thresh,flag,mask,rem']
    rw [ih _ ht (fun j => (Nat.sub_le _ _).trans_lt (hr j))]
    rw [Nat.shiftLeft_eq,Nat.mul_comm (pack f),←pack_scale,←pack_add]
    congr 1
    funext j
    by_cases h : 2^k*den j ≤ r j <;> simp [scalarGridSteps,f,u,t,h]

private theorem scalarGridSteps_eq (den k r : Nat) (hd : 0 < den) :
    scalarGridSteps den k r = min (2^k-1) (r/den) := by
  induction k generalizing r with
  | zero => simp [scalarGridSteps]
  | succ k ih =>
    rw [scalarGridSteps,pow_succ']
    by_cases h : 2^k*den ≤ r
    · rw [if_pos h,ih,Nat.mul_comm (2^k) den,
        Nat.sub_mul_div_of_le r den (2^k) (by simpa [Nat.mul_comm] using h)]
      have bound := (Nat.le_div_iff_mul_le hd).2 h
      have pos : 0 < 2^k := Nat.two_pow_pos k
      omega
    · rw [if_neg h,ih]
      have bound : r/den < 2^k := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
      omega

private theorem final_clip (s den : Nat) (hd : 0 < den) :
    1 + scalarGridSteps den 18 (s*2^21+29360127) = indexNat s den := by
  rw [scalarGridSteps_eq _ _ _ hd,indexNat]
  have he : (s+14)*2097152+den-1 = (s*2^21+29360127)+den := by
    norm_num <;> omega
  rw [he,Nat.add_div_right _ hd]
  norm_num
  omega

/-- Agreement for every box. Only one broadcast denominator shift, comparison,
masked subtraction and bit contribution are needed per binary quotient digit. -/
theorem indicesPacked_pack {n : Nat} (s den : Fin n → Nat)
    (hs : ∀ j, s j < 2^32) (hd : ∀ j, 0 < den j) (hn : ∀ j, den j < 2^32) :
    indicesPacked n (pack s) (pack den) = pack (fun j => indexNat (s j) (den j)) := by
  let r : Fin n → Nat := fun j => s j * 2^21 + 29360127
  have hr (j) : r j < modulus := by
    have h := hs j; dsimp [r]
    norm_num [modulus] at h ⊢
    omega
  have hscale (j) : 2^18 * den j < modulus := by
    have h := hn j
    norm_num [modulus] at h ⊢
    omega
  have start : (pack s <<< 21) + 29360127*copies n 1 = pack r := by
    rw [Nat.shiftLeft_eq,Nat.mul_comm (pack s),←pack_scale,copies,←pack_scale,←pack_add]
    congr 1
    funext j
    simp [r,Nat.mul_comm]
  rw [indicesPacked,indicesWithUnit,start,gridSteps_pack den 18 r hscale hr,copies,←pack_add]
  congr 1
  funext j
  exact final_clip (s j) (den j) (hd j)

theorem indexNat_source (s den : Nat) :
    (indexNat s den : Int) = min PN4.Certificate.K (max 1
      (PN4.Certificate.up (((s:Int)+14)*8*PN4.Certificate.K) den)) := by
  unfold indexNat PN4.Certificate.K PN4.Certificate.up
  have h : 1 ≤ (s+14)*2097152+den := by omega
  push_cast [Int.natCast_sub h]
  ring_nf

/-- Directly read the grid index in a specified box and recover the signed-integer
expression used by the original checker. -/
theorem slot_indicesPacked {n : Nat} (s den : Fin n → Nat)
    (hs : ∀ j, s j < 2^32) (hd : ∀ j, 0 < den j) (hn : ∀ j, den j < 2^32) (j : Fin n) :
    (slot (indicesPacked n (pack s) (pack den)) j.val : Int) =
      min PN4.Certificate.K (max 1 (PN4.Certificate.up (((s j:Int)+14)*8*PN4.Certificate.K) (den j))) := by
  have small (i : Fin n) : indexNat (s i) (den i) < radix :=
    (Nat.min_le_left _ _).trans_lt (by decide : 262144 < radix)
  rw [indicesPacked_pack s den hs hd hn,slot_pack _ small j.val,dif_pos j.isLt]
  exact indexNat_source _ _

end PN4.CrossLeaf
