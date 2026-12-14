import PN4.CertificateThreshold
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace PN4.Certificate

/-- Rational quadratic minorant on [1/49,1], with a small mesh interpolation allowance. -/
private def quad {R : Type*} [Field R] (x : R) : R :=
  (-251003*x^2 + 180357*x + 4356)/100000

private def lowerAt (i : Nat) : ℚ :=
  let k := (98/i).log2
  let r : ℚ := 98/((i:ℚ)*2^k)
  (i:ℚ)/98 * ((k:ℚ)*logLower 2 15 + logLower r 15)

private def endpointOK (i : Nat) : Bool :=
  let k := (98/i).log2
  decide ((1:ℚ) ≤ 98/((i:ℚ)*2^k) ∧
    quad ((i:ℚ)/98) + 7/100000 ≤ lowerAt i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allEndpoints : ((List.range 97).map (· + 2)).all endpointOK = true := by
  decide +kernel

private theorem endpoint {i : Nat} (hi : 2 ≤ i) (hi' : i ≤ 98) :
    quad ((i:ℝ)/98) + 7/100000 ≤ Real.negMulLog ((i:ℝ)/98) := by
  have hm : i ∈ ((List.range 97).map (·+2)) := List.mem_map.mpr
    ⟨i-2, List.mem_range.mpr (by omega), by omega⟩
  have H := List.all_eq_true.mp allEndpoints i hm
  let k := (98/i).log2
  let r : ℚ := 98/((i:ℚ)*2^k)
  have ⟨hr,hv⟩ : 1 ≤ r ∧ quad ((i:ℚ)/98) + 7/100000 ≤ lowerAt i := by simpa [endpointOK, r, k] using H
  have hi₀ : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hr₀ : (0:ℝ) < r := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hr)
  have he : (2:ℝ)^k*(r:ℝ) = 98/(i:ℝ) := by dsimp [r]; push_cast; field_simp
  have hlog : -Real.log ((i:ℝ)/98) = k*Real.log 2 + Real.log (r:ℝ) := by
    rw [← Real.log_inv, inv_div, ← he, Real.log_mul (by positivity) hr₀.ne', Real.log_pow]
  have H₂ := (log_interval (r:=2) (by decide) 15).1
  norm_num only [Rat.cast_ofNat] at H₂
  have Hr := (log_interval hr 15).1
  have Hb : (lowerAt i : ℝ) ≤ Real.negMulLog ((i:ℝ)/98) := by
    rw [Real.negMulLog_def]
    change _ ≤ -((i:ℝ)/98) * _
    rw [neg_mul, ← mul_neg, hlog]
    unfold lowerAt
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left H₂ (by positivity)) Hr
  apply le_trans _ Hb
  unfold quad at *
  have hv' := (Rat.cast_le (K := ℝ)).2 hv
  push_cast at hv'
  exact hv'

/-- Interpolation of the certified mesh polynomial using concavity on each closed interval. -/
theorem analytic_minorant {x : ℝ} (hx : 1/49 ≤ x) (hx' : x ≤ 1) :
    quad x ≤ Real.negMulLog x := by
  by_cases he : x = 1
  · subst x; norm_num [quad]
  have hx'' : x < 1 := lt_of_le_of_ne hx' he
  let i := ⌊98*x⌋₊
  have hp : 0 ≤ 98*x := by linarith
  have hi : 2 ≤ i := Nat.le_floor (by push_cast; linarith)
  have hi' : i < 98 := (Nat.floor_lt hp).2 (by push_cast; linarith)
  let a : ℝ := i/98
  let u : ℝ := (i+1)/98
  let t : ℝ := 98*x-i
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have ht : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hp)
  have ht' : 0 ≤ 1-t := by have := Nat.lt_floor_add_one (98*x); dsimp [t,i]; linarith
  have hre : (1-t)*a+t*u = x := by dsimp [a,u,t]; ring
  have hC := Real.concaveOn_negMulLog.2 (show a ∈ Set.Ici (0:ℝ) from ha)
    (show u ∈ Set.Ici (0:ℝ) from hu) ht' ht (by ring)
  simp only [smul_eq_mul, hre] at hC
  have hA := endpoint hi (by omega)
  have hU := endpoint (i:=i+1) (by omega) (by omega)
  push_cast at hU
  change quad a + 7/100000 ≤ Real.negMulLog a at hA
  change quad u + 7/100000 ≤ Real.negMulLog u at hU
  have hL := add_le_add (mul_le_mul_of_nonneg_left hA ht') (mul_le_mul_of_nonneg_left hU ht)
  apply le_trans _ (hL.trans hC)
  have hid : (1-t)*(quad a+7/100000)+t*(quad u+7/100000)-quad x =
      7/100000-251003/(100000*98^2)*t*(1-t) := by
    dsimp [quad,a,u,t]; ring
  nlinarith only [hid,sq_nonneg (t-1/2)]

/-- Thirty probabilities with the two PN4 pure-state moments and minimum ≥ 1/49
have total base-two entropy strictly greater than the original threshold. -/
theorem analytic_entropy {ι : Type*} [Fintype ι] (hn : Fintype.card ι = 30)
    (p : ι → ℝ) (hmin : ∀ j, 1/49 ≤ p j) (hmax : ∀ j, p j ≤ 1)
    (hs : ∑ j, p j = 6) (hs₂ : ∑ j, (p j)^2 = 2) :
    PN4.V5 < ∑ j, PN4.eta (p j) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => analytic_minorant (hmin j) (hmax j))
  have hquad : ∑ j, quad (p j) = ((-251003:ℝ)*2 + 180357*6 + 4356*30)/100000 := by
    simp [quad, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hn, hs, hs₂]
    <;> ring
  rw [hquad] at h
  have hv := threshold_calibrated.2
  norm_num [threshold,T] at hv
  have hlt : PN4.V5*Real.log 2 < ∑ j, Real.negMulLog (p j) := lt_of_lt_of_le (by linarith) h
  change PN4.V5 < ∑ j, Real.negMulLog (p j) / Real.log 2
  rw [← Finset.sum_div, lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  exact hlt

#print axioms analytic_entropy
end PN4.Certificate
