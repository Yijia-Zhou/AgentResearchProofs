import PN4.Local
import PN4.CertificateThreshold

noncomputable section
namespace PN4.Local
open Set

theorem curvature_constant : 12 + PN4.V5*Real.log 2 - 6*Real.log 3 ≤ 13 := by
  have hV := PN4.Certificate.threshold_calibrated.2
  have h3 := (PN4.Certificate.log_interval (r := 3) (by decide) 2).1
  norm_num [PN4.Certificate.logLower, PN4.Certificate.logPoly] at h3
  norm_num [PN4.Certificate.threshold, PN4.Certificate.T] at hV
  linarith

theorem homogeneous_taylor_thirteen {ι : Type*} [Fintype ι] (x y u v : ι → ℝ) (n m U : ℝ)
    (positiveNorm : ∀ t ∈ Icc (0:ℝ) 1, 0 < normPath n m U t)
    (parseval : ∑ i, speed (u i) (v i) = 6*U)
    (moment : ∀ t ∈ Ioo (0:ℝ) 1, ∑ i, speed (u i) (v i) * energy (x i) (y i) (u i) (v i) t
        ≤ 2*normPath n m U t*U) :
    homogeneousLine x y u v n m U (PN4.V5 * Real.log 2) 0 +
      homogeneousSlope x y u v n m U (PN4.V5 * Real.log 2) 0 -
      13*U ≤ homogeneousLine x y u v n m U (PN4.V5 * Real.log 2) 1 := by
  have hU : 0 ≤ U := by
    have hw : 0 ≤ ∑ i, speed (u i) (v i) :=
      Finset.sum_nonneg (fun i _ => by unfold speed; positivity)
    linarith
  linarith only [mul_le_mul_of_nonneg_right curvature_constant hU,
    homogeneous_taylor x y u v n m U (PN4.V5 * Real.log 2) positiveNorm parseval moment]

/-- Convert homogeneous natural entropy back to the normalized bit entropy,
including vanishing probabilities. -/
theorem homogeneous_identity {ι : Type*} [Fintype ι] (s : ι → ℝ) {N : ℝ}
    (hN : 0 < N) (hs : ∑ i, s i = 6*N) :
    6 * (N*Real.log N) - (PN4.V5*Real.log 2)*N + ∑ i, -(s i*Real.log (s i)) =
      N*Real.log 2*((∑ i, PN4.eta (s i/N)) - PN4.V5) := by
  have hb := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have he (i : ι) : N * Real.log 2 * PN4.eta (s i/N) =
      s i*Real.log N - s i*Real.log (s i) := by
    by_cases hz : s i=0
    · simp [hz, PN4.eta]
    unfold PN4.eta
    rw [Real.log_div hz hN.ne']
    field_simp
    ring
  rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl (fun i _ => he i),
    Finset.sum_sub_distrib, ← Finset.sum_mul, hs, Finset.sum_neg_distrib]
  ring

#print axioms homogeneous_taylor_thirteen
#print axioms homogeneous_identity
end PN4.Local

