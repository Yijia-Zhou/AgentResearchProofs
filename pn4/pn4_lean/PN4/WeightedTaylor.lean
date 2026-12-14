import PN4.Chart
import PN4.EqualityWeight

noncomputable section
namespace PN4
open Finset

def weightAt (z : Vec) (i : Outcome) : ℝ :=
  -Real.log (Complex.normSq (amplitudes z i) / mass z)

theorem gap_eq_weighted (z : Vec) (hn : 0 < mass z) :
    gap z = (∑ i, weightAt z i * Complex.normSq (amplitudes z i)) - (V5*Real.log 2)*mass z := by
  have hb : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have he (i : Outcome) : mass z * Real.log 2 * eta (prob (normalized z) i.1 i.2) =
      weightAt z i * Complex.normSq (amplitudes z i) := by
    rw [normalized_prob]; unfold eta weightAt
    field_simp [hn.ne',hb]
  have hs : S (normalized z) = ∑ i : Outcome, eta (prob (normalized z) i.1 i.2) := by
    rw [Fintype.sum_prod_type]; rfl
  rw [gap, hs, mul_sub, Finset.mul_sum, sum_congr rfl (fun i _ => he i)]
  ring

private theorem column_cross (z u : Vec) :
    (∑ i : Outcome, (star (amplitudes z i) * amplitudes u i).re) = 6*crossTerm z u := by
  have h (v) : ∑ i, Complex.normSq (amplitudes v i) = 6*mass v := by
    simpa [Fintype.sum_prod_type, amplitudes] using frame_first v
  have hL (i) : amplitudes (line z u 1) i = amplitudes z i + amplitudes u i := by
    simp [line,amplitudes,amp,mul_add,Finset.sum_add_distrib]
  have hx (a b : ℂ) : Complex.normSq (a+b) = Complex.normSq a + Complex.normSq b +
      2*(star a * b).re := by simp [Complex.normSq_apply]; ring
  have hh := h (line z u 1)
  simp_rw [hL,hx,Finset.sum_add_distrib,← Finset.mul_sum,h z,h u] at hh
  have hm : mass (line z u 1) = mass z + mass u + 2*crossTerm z u := by
    simp only [mass, line, Complex.ofReal_one, one_mul, hx, Finset.sum_add_distrib, ← Finset.mul_sum,
      crossTerm, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  rw [hm] at hh; linarith

theorem chart_weighted_taylor (z u : Vec) (hz : z 0=1) (hu : u 0=0) :
    (∑ i, weightAt z i * Complex.normSq (amplitudes z i)) - (V5*Real.log 2)*mass z +
    2*((∑ i, weightAt z i * (star (amplitudes z i) * amplitudes u i).re) -
      (V5*Real.log 2)*crossTerm z u) - 13*mass u ≤ gap (line z u 1) := by
  have hn : 0 < mass z := Finset.sum_pos' (fun x _ => Complex.normSq_nonneg _) ⟨0, mem_univ _, by simp [hz]⟩
  have he (i) :
      Local.slopeTerm (amplitudes z i).re (amplitudes z i).im (amplitudes u i).re (amplitudes u i).im 0 =
      2*(weightAt z i*(star (amplitudes z i)*amplitudes u i).re) -
      (2*(Real.log (mass z)+1))*(star (amplitudes z i)*amplitudes u i).re := by
    by_cases h : amplitudes z i = 0
    · simp [Local.slopeTerm, Local.radial, h]
    have h' : Complex.normSq (amplitudes z i) ≠ 0 := by simpa using h
    rw [weightAt, Real.log_div h' hn.ne']
    simp [Local.slopeTerm, Local.radial, Local.energy, Complex.normSq_apply, sq]
    ring
  have ht := chart_taylor z u hz hu
  rw [gap_eq_weighted z hn] at ht
  simp only [Local.homogeneousSlope, Local.normPath, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
    he, Finset.sum_sub_distrib, ← Finset.mul_sum, column_cross] at ht
  linarith only [ht]

theorem chart_approx_taylor (z u : Vec) (hz : z 0=1) (hu : u 0=0) (W : Outcome → ℝ)
    (hW : ∀ i, 0 < Complex.normSq (amplitudes z i)/mass z → W i ≤ weightAt z i)
    (hE : ∀ i, ‖amplitudes z i‖ * |weightAt z i - W i| ≤ 3/500) :
    (∑ i, W i * Complex.normSq (amplitudes z i)) - (V5*Real.log 2)*mass z +
    2*((∑ i, W i * (star (amplitudes z i) * amplitudes u i).re) -
      (V5*Real.log 2)*crossTerm z u) - 13*mass u - Real.sqrt (mass u)/6 ≤ gap (line z u 1) := by
  have hn : 0 < mass z := Finset.sum_pos' (fun x _ => Complex.normSq_nonneg _) ⟨0, mem_univ _, by simp [hz]⟩
  have ec := Finset.sum_le_sum (s := (Finset.univ : Finset Outcome)) (fun i _ =>
    show W i * Complex.normSq (amplitudes z i) ≤ weightAt z i * Complex.normSq (amplitudes z i) from by
      rcases (Complex.normSq_nonneg (amplitudes z i)).eq_or_lt with he|hp
      · simp [← he]
      · exact mul_le_mul_of_nonneg_right (hW i (div_pos hp hn)) hp.le)
  let d (i : Outcome) := (star (amplitudes z i) * amplitudes u i).re
  have hD (i) : |(weightAt z i-W i)*d i| ≤ (3/500)*‖amplitudes u i‖ := by
    rw [abs_mul]
    have hl : |d i| ≤ ‖amplitudes z i‖ * ‖amplitudes u i‖ := by
      simpa [d, norm_mul] using Complex.abs_re_le_norm (star (amplitudes z i) * amplitudes u i)
    calc _ ≤ _ := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
         _ = (‖amplitudes z i‖ * |weightAt z i-W i|)*‖amplitudes u i‖ := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (hE i) (norm_nonneg _)
  have h := Certificate.sum_weight_error (ι := Outcome) (by decide) _ _ (mass u)
    (Finset.sum_nonneg (fun x _ => Complex.normSq_nonneg _))
    (by simpa [amplitudes, Fintype.sum_prod_type, Complex.sq_norm] using frame_first u)
    (fun i => norm_nonneg (amplitudes u i)) hD
  simp only [sub_mul, Finset.sum_sub_distrib] at h
  have h' := (abs_le.mp h).1
  dsimp only [d] at h'
  linarith only [ec, h', chart_weighted_taylor z u hz hu]

end PN4

