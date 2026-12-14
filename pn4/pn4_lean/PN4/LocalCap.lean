import PN4.Local

/-! Sharp quadratic majorant of the positive-probability entropy tangent remainder.
We compare second derivatives along the two segments leaving 1. -/
noncomputable section
namespace PN4.Local
open Set

def entropyDefect (s : ℝ) := s*Real.log s-s+1
private def chord (s t : ℝ) := 1+t*(s-1)
private def defectSlope (s t : ℝ) := (s-1)*Real.log (chord s t)

private theorem chord_pos {s t : ℝ} (hs : 0 < s) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < chord s t := by
  unfold chord
  by_cases he : t = 1
  · simpa [he] using hs
  nlinarith only [ht.2.lt_of_ne he, mul_nonneg ht.1 hs.le]

private theorem chord_deriv (s t : ℝ) : HasDerivAt (chord s) (s-1) t := by
  apply HasDerivAt.congr_deriv (((hasDerivAt_id t).mul_const (s-1)).const_add 1)
  simp

private theorem defect_deriv {s t : ℝ} (h : chord s t ≠ 0) :
    HasDerivAt (fun z => entropyDefect (chord s z)) (defectSlope s t) t := by
  have hd := chord_deriv s t
  apply HasDerivAt.congr_deriv (((((Real.hasDerivAt_mul_log h).comp t hd).sub hd)).add_const 1)
  unfold defectSlope
  ring

private theorem defect_second {s t : ℝ} (h : chord s t ≠ 0) :
    HasDerivAt (defectSlope s) ((s-1)^2 / chord s t) t := by
  apply HasDerivAt.congr_deriv (((chord_deriv s t).log h).const_mul (s-1))
  ring

theorem entropyDefect_scaled {y s : ℝ} (hy : 0 < y) (hys : y ≤ s) :
    (1-y)^2 * entropyDefect s ≤ (s-1)^2 * entropyDefect y := by
  have hs := hy.trans_le hys
  let H := fun t => (s-1)^2 * entropyDefect (chord y t) - (1-y)^2 * entropyDefect (chord s t)
  let G := fun t => (s-1)^2 * defectSlope y t - (1-y)^2 * defectSlope s t
  have ht := taylor_on_segment (F := H) (G := G) 0 ∅ (by
    intro t ht
    exact ((defect_deriv (chord_pos hy ht).ne').const_mul _).sub
      ((defect_deriv (chord_pos hs ht).ne').const_mul _)) (by
    intro t ht
    exact (((defect_second (chord_pos hy ht).ne').const_mul _).sub
      ((defect_second (chord_pos hs ht).ne').const_mul _)).continuousAt.continuousWithinAt) (by
    intro t ht _
    have ht' := Ioo_subset_Icc_self ht
    have hpy := chord_pos hy ht'
    have hps := chord_pos hs ht'
    have hxy : chord y t ≤ chord s t := by
      unfold chord
      nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr hys)]
    refine ⟨_, ((defect_second hpy.ne').const_mul _).sub ((defect_second hps.ne').const_mul _), ?_⟩
    have hi := one_div_le_one_div_of_le hpy hxy
    have h := mul_le_mul_of_nonneg_left hi (show 0 ≤ (s-1)^2*(1-y)^2 by positivity)
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith only [h])
  simp [H,G,chord,entropyDefect,defectSlope] at ht ⊢
  linarith

/-- Weight used by the local matrix certificate. -/
def capWeight (p y : ℝ) := entropyDefect y / (p*(1-y)^2)

theorem positive_tangent_bound {p q y : ℝ} (hp : 0 < p) (hy : 0 < y) (hy' : y < 1)
    (hqp : y ≤ q/p) :
    -q*Real.log q ≥ -p*Real.log p + (-1-Real.log p)*(q-p) - capWeight p y*(q-p)^2 := by
  have hq : 0 < q := pos_of_mul_pos_left (show 0 < q * p⁻¹ from hy.trans_le hqp) (inv_nonneg.mpr hp.le)
  have h := entropyDefect_scaled hy hqp
  have hpos : 0 < (1-y)^2 := sq_pos_of_pos (sub_pos.mpr hy')
  unfold entropyDefect at h
  rw [Real.log_div hq.ne' hp.ne'] at h
  unfold capWeight entropyDefect
  field_simp [hp.ne', hpos.ne'] at h ⊢
  nlinarith only [h]

theorem zero_tangent_bound {t T a : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    t*a*Real.log (1/T) ≤ -(t*a)*Real.log (t*a) := by
  have hq := mul_nonneg ht ha
  by_cases hz : t*a = 0
  · simp [hz]
  have hm := Real.log_le_log (lt_of_le_of_ne hq (Ne.symm hz)) ((mul_le_of_le_one_right ht ha').trans htT)
  rw [one_div, Real.log_inv]
  nlinarith [mul_le_mul_of_nonneg_left hm hq]

#print axioms entropyDefect_scaled
#print axioms positive_tangent_bound
#print axioms zero_tangent_bound




/-- Ratio of the perturbed and unperturbed squared amplitudes.
The direction is bounded by the norm of the projection perpendicular to the centre. -/
theorem cap_ratio {a b : ℂ} {p t T : ℝ} (hp : 0 < p) (hpa : ‖a‖^2 = p)
    (hb : ‖b‖ ≤ Real.sqrt (1-p)) (ht : 0 ≤ t) (htT : t ≤ T)
    (hY : 0 ≤ Real.sqrt (1-T) - Real.sqrt T * Real.sqrt (1-p) / Real.sqrt p) :
    (Real.sqrt (1-T) - Real.sqrt T * Real.sqrt (1-p) / Real.sqrt p)^2 ≤
      ‖(Real.sqrt (1-t) : ℂ)*a + (Real.sqrt t : ℂ)*b‖^2 / p := by
  have ha : ‖a‖ = Real.sqrt p := by rw [← hpa, Real.sqrt_sq (norm_nonneg _)]
  have ht0 := ht.trans htT
  have hn := norm_sub_le ((Real.sqrt (1-t) : ℂ)*a + (Real.sqrt t : ℂ)*b)
      ((Real.sqrt t : ℂ)*b)
  simp only [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hn
  have hA := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith : 1-T ≤ 1-t)) (norm_nonneg a)
  have hB := mul_le_mul (Real.sqrt_le_sqrt htT) hb (norm_nonneg _) (Real.sqrt_nonneg _)
  have hsp := Real.sqrt_pos.mpr hp
  have hr : (Real.sqrt (1-T) - Real.sqrt T * Real.sqrt (1-p) / Real.sqrt p)*Real.sqrt p ≤
      ‖(Real.sqrt (1-t) : ℂ)*a + (Real.sqrt t : ℂ)*b‖ := by
    rw [sub_mul, div_mul_cancel₀ _ hsp.ne', ← ha]
    linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg hY hsp.le) hr 2
  rwa [mul_pow, Real.sq_sqrt hp.le, ← le_div_iff₀ hp] at hsq

private theorem weighted_young (r t d e : ℝ) (ht : 0 ≤ t) (htT : t ≤ 1/90)
    (hr : r^2 = t*(1-t)) :
    (2*r*d+t*e)^2 ≤ t * (4*(1+29/200)*d^2 + (1/90)*(1+200/29)*e^2) := by
  have h1 : (2*r*d+t*e)^2 ≤ (1+29/200)*(2*r*d)^2 + (1+200/29)*(t*e)^2 := by
    nlinarith only [sq_nonneg ((29/200)*(2*r*d) - t*e)]
  have h2 : r^2 ≤ t := by nlinarith only [hr, sq_nonneg t]
  have h3 : t^2 ≤ t*(1/90) := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr htT)]
  nlinarith only [h1, mul_le_mul_of_nonneg_right h2 (sq_nonneg d),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg e)]

/-- Weighted tangent errors, summed using the two second-moment identities.
Valid also at t = 0 and the closed upper endpoint. -/
theorem cap_remainder_sum {ι : Type*} [Fintype ι]
    (W D E : ι → ℝ) (t r H : ℝ) (ht : 0 ≤ t) (htT : t ≤ 1/90)
    (hr : r^2 = t*(1-t))
    (hH : ∀ i, max 0 (W i-3/2) ≤ H)
    (hm₁ : ∑ i, (2*r*D i+t*E i)^2 = 2*t)
    (hm₂ : ∑ i, (E i)^2 = 2) :
    ∑ i, W i*(2*r*D i+t*E i)^2 ≤
      t*(3 + 4*(1+29/200)*(∑ i, max 0 (W i-3/2)*(D i)^2) + 2*(1/90)*(1+200/29)*H) := by
  let h i := max 0 (W i-3/2)
  let z i := (2*r*D i+t*E i)^2
  have hw (i : ι) : W i*z i ≤ (3/2)*z i +
      t*(4*(1+29/200))*(h i*(D i)^2) + t*((1/90)*(1+200/29)*H)*(E i)^2 := by
    have he := mul_le_mul_of_nonneg_right (hH i) (sq_nonneg (E i))
    have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ t*((1/90)*(1+200/29)) by positivity)
    have hg := mul_le_mul_of_nonneg_left (weighted_young r t (D i) (E i) ht htT hr)
      (le_max_left 0 (W i-3/2))
    have hj := mul_le_mul_of_nonneg_right (le_max_right 0 (W i-3/2))
      (sq_nonneg (2*r*D i+t*E i))
    dsimp [h,z] at *
    linarith only [he', hg, hj]
  calc
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hw i)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, hm₂]
      change (3/2)*(∑ i, (2*r*D i+t*E i)^2) + _ + _ = _
      rw [hm₁]
      ring

#print axioms cap_remainder_sum


def capFloor (p : ℝ) := (Real.sqrt (1-1/90) - Real.sqrt (1/90) * Real.sqrt (1-p) / Real.sqrt p)^2
def localWeight (p : ℝ) := if p = 0 then 0 else capWeight p (capFloor p)
def localSlope (p : ℝ) := if p = 0 then 0 else -1-Real.log p
def localZero (p : ℝ) := if p = 0 then Real.log 90 else 0

/-- Entropy of the perturbed distribution compared to the tangent quadratic form.
All moments are scalar identities. The analytic argument includes the centre. -/
theorem cap_entropy_from_moments {ι : Type*} [Fintype ι]
    (p a d q : ι → ℝ) (t r H : ℝ) (ht : 0 ≤ t) (htT : t ≤ 1/90)
    (hr : r^2 = t*(1-t)) (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, a i ∈ Icc (0:ℝ) 1)
    (hz : ∀ i, p i=0 → d i=0)
    (hq : ∀ i, q i-p i = 2*r*d i + t*(a i-p i))
    (hy : ∀ i, p i ≠ 0 → capFloor (p i) ∈ Ioo (0:ℝ) 1 ∧ capFloor (p i) ≤ q i/p i)
    (hH : ∀ i, max 0 (localWeight (p i)-3/2) ≤ H)
    (hm₁ : ∑ i, (q i-p i)^2 = 2*t) (hm₂ : ∑ i, (a i-p i)^2 = 2)
    (stationary : ∑ i, localSlope (p i)*d i = 0) :
    t*((∑ i, (localZero (p i)*a i + localSlope (p i)*(a i-p i)))
      - 3 - 4*(1+29/200)*(∑ i, max 0 (localWeight (p i)-3/2)*(d i)^2)
      - 2*(1/90)*(1+200/29)*H) ≤
    (∑ i, -q i*Real.log (q i)) - (∑ i, -p i*Real.log (p i)) := by
  have point (i : ι) : -p i*Real.log (p i) + t*(localZero (p i)*a i) +
      localSlope (p i)*(q i-p i) - localWeight (p i)*(q i-p i)^2 ≤ -q i*Real.log (q i) := by
    by_cases hi : p i = 0
    · have hqi := hq i
      simp [hi,hz i hi] at hqi
      have hl := zero_tangent_bound ht htT (ha i).1 (ha i).2
      norm_num [hi, hqi, localZero, localSlope, localWeight] at hl ⊢
      linarith only [hl]
    · have hl := positive_tangent_bound (lt_of_le_of_ne (hp i) (Ne.symm hi))
        ((hy i hi).1.1) ((hy i hi).1.2) ((hy i hi).2)
      simpa [localSlope, localZero, localWeight,hi] using hl
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htang : ∑ i, localSlope (p i)*(q i-p i) =
      t*∑ i, localSlope (p i)*(a i-p i) := by
    simp_rw [hq]
    have eqn (i : ι) : localSlope (p i)*(2*r*d i+t*(a i-p i)) =
        2*r*(localSlope (p i)*d i)+t*(localSlope (p i)*(a i-p i)) := by ring
    simp_rw [eqn]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, stationary]
    ring
  rw [htang] at hsum
  have hrem := cap_remainder_sum (fun i => localWeight (p i)) d (fun i => a i-p i)
    t r H ht htT hr hH (by simpa only [← hq] using hm₁) hm₂
  simp only [← hq] at hrem
  rw [Finset.sum_add_distrib]
  linarith only [hsum, hrem]

#print axioms cap_entropy_from_moments
end PN4.Local

