import PN4.StrictFinish
import PN4.EqualityAmplitude
import PN4.LogGridCore

namespace PN4.StrictFinish
open Certificate Finset

theorem table_value_range (w : Array Nat) (k : Nat) :
    0 ≤ LogGrid.valueAt w k ∧ LogGrid.valueAt w k < 16777216 := by
  unfold LogGrid.valueAt
  constructor
  · exact Int.natCast_nonneg _
  · exact Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide : 0 < 16777216))

theorem coefficient_bound (d : Fin 6) (n : I5) (v : Fin 9) :
    |(rowEntry d n v).1| ≤ 1073741824 ∧ |(rowEntry d n v).2| ≤ 1073741824 :=
  (by decide +kernel : ∀ d n v, |(rowEntry d n v).1| ≤ 1073741824 ∧
    |(rowEntry d n v).2| ≤ 1073741824) d n v

private theorem dot_bound {m : Fin 8 → Int} (hm : ∀ i, |m i| ≤ 16384) {f : Fin 9 → Int}
    (hf : ∀ i, |f i| ≤ 1073741824) : |dotTicks m f| ≤ 9*16384*1073741824 := by
  have hu (i : Fin 9) : |inTicks m i| ≤ 16384 :=
    Fin.cases (by change |(16384:Int)| ≤ 16384; decide) (fun j => hm j) i
  calc |dotTicks m f| ≤ ∑ i, |inTicks m i * f i| := abs_sum_le_sum_abs _ _
       _ ≤ ∑ _i : Fin 9, (16384*1073741824 : Int) :=
         sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul (hu i) (hf i) (abs_nonneg _) (by decide)
       _ = _ := by norm_num

private theorem div_bound {x : Int} {d k : Nat} (hd : 0 < d)
    (hx : |x| ≤ (k:Int)*d) : |x.tdiv d| ≤ k := by
  have h : x.natAbs ≤ k*d := by exact_mod_cast (show (x.natAbs:Int) ≤ (k:Int)*d by simpa using hx)
  have hq : x.natAbs / d ≤ k := (Nat.div_le_div_right h).trans (by simp [Nat.ne_of_gt hd])
  have hq' : (x.tdiv d).natAbs ≤ k := by rw [Int.natAbs_tdiv]; exact hq
  simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hq')

/-- Bounds in the integer scales of the review, valid on every accepted midpoint. -/
theorem amplitude_bounds {m : Fin 8 → Int} (hm : ∀ i, |m i| ≤ 16384) (d : Fin 6) (n : I5) :
    let a := amplitude (Samples.rows.getD (5*d.val+n.val) []) (List.ofFn m)
    |a.1| ≤ 301989888 ∧ |a.2| ≤ 301989888 := by
  rw [amplitude_formula]
  exact ⟨div_bound (d:=524288) (k:=301989888) (by decide) (dot_bound hm (fun v => (coefficient_bound d n v).1)),
         div_bound (d:=524288) (k:=301989888) (by decide) (dot_bound hm (fun v => (coefficient_bound d n v).2))⟩

theorem direction_bound {m : Fin 8 → Int} (hm : ∀ i, |m i| ≤ 16384)
    (d : Fin 6) (n : I5) (v : Fin 9) :
    let a := amplitude (Samples.rows.getD (5*d.val+n.val) []) (List.ofFn m)
    let p := rowEntry d n v
    |(p.1*a.1+p.2*a.2).tdiv A| ≤ 603979776 := by
  dsimp only
  apply div_bound (d:=1073741824) (k:=603979776) (by decide)
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (coefficient_bound d n v).1 (amplitude_bounds hm d n).1 (abs_nonneg _) (by decide))
    (mul_le_mul (coefficient_bound d n v).2 (amplitude_bounds hm d n).2 (abs_nonneg _) (by decide))

end PN4.StrictFinish
