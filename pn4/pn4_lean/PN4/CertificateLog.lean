import PN4.CertificateSamples
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace PN4.Certificate

/-- Twice the hyperbolic arctangent series, truncated after n terms. -/
def logPoly (q : ℚ) : Nat → ℚ
  | 0 => 0
  | n+1 => logPoly q n + 2*q^(2*n+1)/(2*n+1)

private theorem logPoly_cast (q : ℚ) (n : Nat) :
    ((logPoly q n : ℚ) : ℝ) = 2 * ∑ i ∈ Finset.range n, (q:ℝ)^(2*i+1)/(2*i+1) := by
  induction n with
  | zero => simp [logPoly]
  | succ n ih =>
    simp [logPoly, Finset.sum_range_succ, ih, mul_add]
    <;> ring

def logLower (r : ℚ) (n : Nat) : ℚ :=
  logPoly ((r-1)/(r+1)) n

def logUpper (r : ℚ) (n : Nat) : ℚ :=
  let q := (r-1)/(r+1)
  logLower r n + 2*q^(2*n+1)/(1-q^2)

/-- Real logarithm bounds from rational arithmetic, valid for every r ≥ 1. -/
theorem log_interval {r : ℚ} (hr : 1 ≤ r) (n : Nat) :
    (logLower r n : ℝ) ≤ Real.log (r:ℝ) ∧ Real.log (r:ℝ) ≤ (logUpper r n : ℝ) := by
  have hr' : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  let q : ℚ := (r-1)/(r+1)
  have hq : 0 ≤ (q:ℝ) := by dsimp [q]; push_cast; positivity [show (0:ℝ) ≤ r-1 by linarith]
  have hq' : (q:ℝ) < 1 := by
    dsimp [q]; push_cast; apply (div_lt_iff₀ (by linarith)).2; linarith
  have hid : ((1+(q:ℝ))/(1-(q:ℝ))) = (r:ℝ) := by
    dsimp [q]; push_cast
    field_simp [show (r:ℝ)+1 ≠ 0 by linarith]
    <;> ring
  have lo := Real.sum_range_le_log_div hq hq' n
  have hi := Real.log_div_le_sum_range_add hq hq' n
  rw [hid] at lo hi
  change (logPoly q n : ℝ) ≤ _ ∧ _ ≤ ((logPoly q n + 2*q^(2*n+1)/(1-q^2) : ℚ) : ℝ)
  push_cast
  rw [logPoly_cast]
  constructor
  · linarith
  · rw [mul_div_assoc]
    linarith

def shift (w : Weight) : Nat := (K.toNat / w.index.toNat).log2

/-- Exact rational envelope for -ln(index/K), after scaling the ratio by a power of 2. -/
def logCalibrated (w : Weight) : Bool :=
  let k := shift w
  let r : ℚ := K / ((w.index : ℚ)*2^k)
  let v : ℚ := (w.value : ℚ)/B
  0 < w.index && 1 ≤ r && v ≤ (k:ℚ)*logLower 2 15 + logLower r 15 &&
    (k:ℚ)*logUpper 2 15 + logUpper r 15 < v + 2/(B:ℚ)

theorem logCalibrated_sound {w : Weight} (h : logCalibrated w = true) :
    (w.value:ℝ)/B ≤ -Real.log ((w.index:ℝ)/K) ∧
    -Real.log ((w.index:ℝ)/K) < (w.value:ℝ)/B + 2/(B:ℝ) := by
  let k := shift w
  let r : ℚ := K / ((w.index : ℚ)*2^k)
  have ⟨⟨⟨hi, hr⟩, hl⟩, hu⟩ :
      ((0 < w.index ∧ 1 ≤ r) ∧ (w.value:ℚ)/B ≤ (k:ℚ)*logLower 2 15 + logLower r 15) ∧
      (k:ℚ)*logUpper 2 15 + logUpper r 15 < (w.value:ℚ)/B + 2/(B:ℚ) := by
    simpa [logCalibrated,k,r] using h
  have hr' : (0:ℝ) < (r:ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hr)
  have hi' : (0:ℝ) < (w.index:ℝ) := by exact_mod_cast hi
  have he : (2:ℝ)^k*(r:ℝ) = (K:ℝ)/(w.index:ℝ) := by
    dsimp [r]
    push_cast
    field_simp
  have hlog : -Real.log ((w.index:ℝ)/K) = k*Real.log 2 + Real.log (r:ℝ) := by
    rw [← Real.log_inv, inv_div, ← he, Real.log_mul (by positivity) hr'.ne', Real.log_pow]
  have H₂ := log_interval (r := 2) (by decide) 15
  norm_num only [Rat.cast_ofNat] at H₂
  have Hr := log_interval hr 15
  rw [hlog]
  have Hlo : (w.value:ℝ)/B ≤ (k:ℝ)*(logLower 2 15 : ℝ) + (logLower r 15 : ℝ) := by exact_mod_cast hl
  have Hhi : (k:ℝ)*(logUpper 2 15 : ℝ) + (logUpper r 15 : ℝ) < (w.value:ℝ)/B + 2/(B:ℝ) := by exact_mod_cast hu
  exact ⟨Hlo.trans (add_le_add (mul_le_mul_of_nonneg_left H₂.1 (by positivity)) Hr.1),
    lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left H₂.2 (by positivity)) Hr.2) Hhi⟩

def weightsUsed : Tree → List Weight
  | .split _ l r => weightsUsed l ++ weightsUsed r
  | .strict w _ => w
  | _ => []

/- The rational bounds for all weights used at record 3968636, checked by kernel reduction. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weakest_weights : (weightsUsed Samples.weakStrictTree).all logCalibrated = true := by
  decide +kernel

theorem weakest_weights_real (w : Weight) (hw : w ∈ weightsUsed Samples.weakStrictTree) :
    (w.value:ℝ)/B ≤ -Real.log ((w.index:ℝ)/K) ∧
    -Real.log ((w.index:ℝ)/K) < (w.value:ℝ)/B + 2/(B:ℝ) :=
  logCalibrated_sound (List.all_eq_true.mp weakest_weights w hw)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch_weights : (weightsUsed Samples.branchTree).all logCalibrated = true := by
  decide +kernel

theorem branch_weights_real (w : Weight) (hw : w ∈ weightsUsed Samples.branchTree) :
    (w.value:ℝ)/B ≤ -Real.log ((w.index:ℝ)/K) ∧
    -Real.log ((w.index:ℝ)/K) < (w.value:ℝ)/B + 2/(B:ℝ) :=
  logCalibrated_sound (List.all_eq_true.mp branch_weights w hw)

#print axioms branch_weights_real
#print axioms weakest_weights_real
end PN4.Certificate
