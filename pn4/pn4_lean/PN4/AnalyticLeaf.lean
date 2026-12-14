import PN4.Chart
import PN4.CertificateGeometry

namespace PN4
noncomputable section
open scoped ComplexOrder
open Certificate (contains)

theorem normalized_eq_projector (z : Vec) :
    normalized z = projector (fun x => z x / (Real.sqrt (mass z) : ℂ)) := by
  have hn : 0 ≤ mass z := Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
  have hs : (Real.sqrt (mass z) : ℂ)^2 = mass z := by exact_mod_cast Real.sq_sqrt hn
  ext x y
  simp only [normalized, projector, Matrix.smul_apply, smul_eq_mul, star_div₀,
    Complex.star_def, Complex.conj_ofReal]
  rw [← hs, ← inv_pow, sq]
  simp only [div_eq_mul_inv]
  ring

theorem normalized_isDensity (z : Vec) (hn : 0 < mass z) : IsDensity (normalized z) := by
  refine ⟨?_, ?_⟩
  · rw [normalized_eq_projector]
    exact Matrix.posSemidef_vecMulVec_self_star _
  · simp [normalized, proj_trace, hn.ne']

/-- The physical conclusion for the complete analytic leaf at original offset 391.
The coordinate chosen by the chart reduction has the smallest probability. -/
theorem analytic_leaf_391 (x : Fin 8 → ℝ) (hx : contains Certificate.Samples.analyticBox x)
    (hmin : ∀ b j, prob (normalized (Certificate.chart x)) none 4 ≤
      prob (normalized (Certificate.chart x)) b j) :
    V5 < S (normalized (Certificate.chart x)) := by
  let z := Certificate.chart x
  have h4 := normalized_prob z (none,4)
  have he : amplitudes z (none,4) = z 4 := by simp [amplitudes, amp, col, apply_ite, ite_mul]
  rw [he] at h4
  have hc : 1/49 ≤ prob (normalized z) none 4 := by
    rw [h4]; exact Certificate.analytic_coordinate x hx
  have hz := normalized_isDensity z (Certificate.mass_pos x)
  change V5 < S (normalized z)
  have hall (b j) : 1/49 ≤ prob (normalized z) b j := hc.trans (hmin b j)
  rw [normalized_eq_projector] at hall hz ⊢
  exact highMinimum_strict _ hz hall

end
end PN4


