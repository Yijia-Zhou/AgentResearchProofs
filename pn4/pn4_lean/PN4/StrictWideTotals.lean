import PN4.StrictWideFields

namespace PN4.StrictWide
open PN4.Certificate Finset
attribute [local irreducible] amplitudeWord weight energy slope rowFields word

private theorem word_sum {n} {ι : Type} (s : Finset ι) (f : ι → Fin n → Nat) :
    word (fun j => ∑ i ∈ s, f i j) = ∑ i ∈ s, word (f i) := by
  induction n with
  | zero => simp [word]
  | succ n ih => simp only [word,ih,Finset.mul_sum,Finset.sum_add_distrib]

private def suffix (f : Fin 30 → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f (Fin.ofNat 30 (29-n)) + suffix f n

private theorem suffix_sum (f : Fin 30 → Nat) : suffix f 30 = ∑ k, f k := by
  simp [suffix,Fin.sum_univ_succ];abel

def sumFields (lookup : Nat → Int) (m : Fin 8 → Int) (j : Fin 10) :=
  ∑ k : Fin 30, rowFields lookup m k j

theorem allTotals (lookup : Nat → Int) (hw : ∀ i, 0 ≤ lookup i ∧ lookup i < 2^24)
    (m : Fin 8 → Int) (hm : ∀ i, |m i| ≤ 16384) :
    totals lookup (StrictFast.tickNorm m) 30 (amplitudeWord m) 0 =
    some (word (sumFields lookup m)) := by
  let f (i : Fin 30) := word (rowFields lookup m i)
  have helper (n : Nat) (hn : n ≤ 30) (acc : Nat) :
      totals lookup (StrictFast.tickNorm m) n (amplitudeWord m >>> (128*(30-n))) acc =
      some (acc+suffix f n) := by
    induction n generalizing acc with
    | zero => simp [totals,suffix]
    | succ n ih =>
      have hk : 29-n < 30 := by omega
      let k : Fin 30 := ⟨29-n,hk⟩
      have eqv : 30-(n+1) = k.val := by dsimp [k];omega
      rw [eqv,totals,rowTotal_eq lookup hw m hm k]
      dsimp only
      rw [←Nat.shiftRight_add,show 128*k.val + 128 = 128*(30-n) by dsimp [k];omega]
      rw [ih (by omega),suffix]
      simp [f,k,Fin.ofNat, Nat.mod_eq_of_lt hk,Nat.add_assoc]
  have e := helper 30 (by decide) 0
  change totals lookup (StrictFast.tickNorm m) 30 (amplitudeWord m >>> 0) 0 = some (0 + suffix f 30) at e
  rw [Nat.shiftRight_zero,Nat.zero_add,suffix_sum] at e
  exact e.trans (congrArg some (word_sum univ (rowFields lookup m)).symm)

theorem sumFields_lt (lookup : Nat → Int) (hw : ∀ i, 0 ≤ lookup i ∧ lookup i < 2^24)
    (m : Fin 8 → Int) (hm : ∀ i, |m i| ≤ 16384) (j : Fin 10) :
    sumFields lookup m j < radix := by
  have h := Finset.sum_le_sum (s:=univ) (fun k _ => fields_bound lookup hw m hm k j)
  unfold sumFields
  exact h.trans_lt (by norm_num [radix])

private theorem w_nonneg (lookup : Nat → Int) (hw : ∀ i, 0 ≤ lookup i ∧ lookup i < 2^24)
    (m : Fin 8 → Int) (k : Fin 30) : 0 ≤ weight lookup m k := (hw _).1

private theorem energy_nonneg (m : Fin 8 → Int) (hm : ∀ i, |m i|≤16384) (k : Fin 30) :
    0 ≤ energy m k := (energy_bound m hm k).1

private theorem gradient_nonneg (m : Fin 8 → Int) (hm : ∀ i, |m i|≤16384) (k : Fin 30) (j : Fin 8) :
    0 ≤ 2^32+slope m k j := by have h := abs_le.mp (slope_bound m hm k j);omega

theorem sumFields_weight (lookup : Nat → Int) (hw : ∀ i, 0 ≤ lookup i ∧ lookup i < 2^24)
    (m : Fin 8 → Int) : (sumFields lookup m 8 : Int) = ∑ k, weight lookup m k := by
  unfold sumFields
  push_cast
  apply sum_congr rfl;intro k _
  unfold rowFields
  change (((weight lookup m k).toNat * 1 : Nat):Int) = _
  simp only [Nat.mul_one,Int.toNat_of_nonneg (w_nonneg lookup hw m k)]

theorem sumFields_energy (lookup : Nat → Int) (hw : ∀ i, 0 ≤ lookup i ∧ lookup i < 2^24)
    (m : Fin 8 → Int) (hm : ∀ j, |m j|≤16384) :
    (sumFields lookup m 9 : Int) = ∑ k, weight lookup m k * energy m k := by
  unfold sumFields
  push_cast
  apply sum_congr rfl;intro k _
  unfold rowFields
  change (((weight lookup m k).toNat * (energy m k).toNat : Nat):Int) = _
  rw [Nat.cast_mul,Int.toNat_of_nonneg (w_nonneg lookup hw m k),Int.toNat_of_nonneg (energy_nonneg m hm k)]

theorem sumFields_dir (lookup : Nat → Int) (hw : ∀ i, 0 ≤ lookup i ∧ lookup i < 2^24)
    (m : Fin 8 → Int) (hm : ∀ j, |m j|≤16384) (j : Fin 8) :
    (sumFields lookup m (Fin.castLE (by decide) j) : Int) =
      2^32*(∑ k, weight lookup m k) + ∑ k, weight lookup m k * slope m k j := by
  unfold sumFields
  rw [Finset.mul_sum,←Finset.sum_add_distrib,Nat.cast_sum]
  apply sum_congr rfl;intro k _
  simp only [rowFields,tagged,Fin.val_castLE,j.isLt,dif_pos,Nat.cast_mul,
    Int.toNat_of_nonneg (w_nonneg lookup hw m k),Int.toNat_of_nonneg (gradient_nonneg m hm k j)]
  ring

end PN4.StrictWide


