import PN4.Frame
import PN4.LocalThreshold
import PN4.CertificateAnalytic
import Mathlib.Tactic

noncomputable section
namespace PN4
open Finset
abbrev Outcome := Option I5 × I5
def amplitudes (z : Vec) (i : Outcome) := amp (col i.1 i.2) z
def line (z u : Vec) (t : ℝ) : Vec := fun x => z x + (t : ℂ) * u x
def crossTerm (z u : Vec) : ℝ := ∑ x, ((z x).re*(u x).re + (z x).im*(u x).im)
def normalized (z : Vec) : Mat := ((mass z : ℂ)⁻¹) • projector z
def gap (z : Vec) := mass z * Real.log 2 * (S (normalized z) - V5)

theorem normalized_prob (z : Vec) (i : Outcome) :
    prob (normalized z) i.1 i.2 = Complex.normSq (amplitudes z i) / mass z := by
  unfold amplitudes
  rw [← prob_projector]
  simp only [prob, normalized, Matrix.smul_apply, smul_eq_mul]
  have h (a b c d : ℂ) : a*(b*c)*d = b*(a*c*d) := by ring
  simp only [h _ ((mass z : ℂ)⁻¹), ← Finset.mul_sum]
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_inv_mul]

private theorem line_mass (z u : Vec) (t : ℝ) :
    mass (line z u t) = Local.normPath (mass z) (crossTerm z u) (mass u) t := by
  unfold mass crossTerm Local.normPath
  simp only [line, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  ring

private theorem line_amp (z u : Vec) (t : ℝ) (i : Outcome) :
    amplitudes (line z u t) i = amplitudes z i + (t:ℂ)*amplitudes u i := by
  simp [amplitudes, line, amp, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

private theorem energy_eq (z u : Vec) (t : ℝ) (i : Outcome) :
    Local.energy (amplitudes z i).re (amplitudes z i).im
      (amplitudes u i).re (amplitudes u i).im t = Complex.normSq (amplitudes (line z u t) i) := by
  simp [line_amp, Local.energy, Complex.normSq_apply, sq]

private theorem speed_eq (u : Vec) (i : Outcome) :
    Local.speed (amplitudes u i).re (amplitudes u i).im = Complex.normSq (amplitudes u i) := by
  simp [Local.speed, Complex.normSq_apply, sq]

private theorem parseval (z : Vec) : ∑ i, Complex.normSq (amplitudes z i) = 6*mass z := by
  simpa [Fintype.sum_prod_type, amplitudes] using frame_first z

private theorem line_gap (z u : Vec) (t : ℝ) (hn : 0 < mass (line z u t)) :
    Local.homogeneousLine (fun i => (amplitudes z i).re) (fun i => (amplitudes z i).im)
      (fun i => (amplitudes u i).re) (fun i => (amplitudes u i).im) (mass z)
      (crossTerm z u) (mass u) (V5*Real.log 2) t = gap (line z u t) := by
  simp only [Local.homogeneousLine, Local.contribution, energy_eq, ← line_mass]
  rw [Local.homogeneous_identity _ hn (parseval _)]
  unfold gap S
  apply congrArg (fun e : ℝ => mass (line z u t) * Real.log 2 * (e - V5))
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro j _
  rw [normalized_prob _ (b,j)]

/-- The eight-real-coordinate chart is z₀ = 1; its directions satisfy u₀ = 0.
The norm and slope use the actual 30 MUB amplitudes. -/
theorem chart_taylor (z u : Vec) (hz : z 0 = 1) (hu : u 0 = 0) :
    gap z + Local.homogeneousSlope (fun i => (amplitudes z i).re) (fun i => (amplitudes z i).im)
      (fun i => (amplitudes u i).re) (fun i => (amplitudes u i).im) (mass z) (crossTerm z u)
      (mass u) (V5*Real.log 2) 0 - 13*mass u ≤ gap (line z u 1) := by
  have hn (t : ℝ) : 0 < mass (line z u t) := by
    apply Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    exact ⟨0, mem_univ _, by simp [line,hz,hu]⟩
  have hm (t : ℝ) : ∑ i : Outcome, Complex.normSq (amplitudes u i) *
      Complex.normSq (amplitudes (line z u t) i) ≤ 2*mass (line z u t)*mass u := by
    rw [Fintype.sum_prod_type]
    unfold amplitudes
    rw [frame_second]
    linarith only [cauchy_mass u (line z u t)]
  have H := Local.homogeneous_taylor_thirteen (fun i => (amplitudes z i).re)
    (fun i => (amplitudes z i).im) (fun i => (amplitudes u i).re)
    (fun i => (amplitudes u i).im) (mass z) (crossTerm z u) (mass u)
    (by intro t _; rw [← line_mass]; exact hn t)
    (by simp only [speed_eq]; exact parseval _)
    (by intro t _; simpa only [speed_eq, energy_eq, ← line_mass] using hm t)
  rw [line_gap _ _ _ (hn 1), line_gap _ _ _ (hn 0)] at H
  simpa only [show line z u 0 = z by funext x; simp [line]] using H

/-- The high-minimum analytic branch, stated directly on a physical pure state. -/
theorem highMinimum_strict (z : Vec) (h : IsDensity (projector z))
    (hmin : ∀ b j, 1/49 ≤ prob (projector z) b j) : V5 < S (projector z) := by
  have ht := h.2
  rw [proj_trace] at ht
  have hz : mass z = 1 := by exact_mod_cast ht
  let p := fun i : Outcome => Complex.normSq (amplitudes z i)
  have hp (i : Outcome) : prob (projector z) i.1 i.2 = p i := prob_projector _ _ _
  have hs : ∑ i, p i = 6 := by simpa [p, hz] using parseval z
  have hm := frame_second z z
  have haa : amp z z = (mass z : ℂ) := by
    simp [amp, mass, Complex.normSq_eq_conj_mul_self]
  rw [haa, hz] at hm
  have hsq : ∑ i, (p i)^2 = 2 := by
    norm_num [p, amplitudes, Fintype.sum_prod_type, sq] at hm ⊢
    exact hm
  have hmax (i : Outcome) : p i ≤ 1 := by
    simpa [p, amplitudes, col_mass, hz] using cauchy_mass (col i.1 i.2) z
  have H := Certificate.analytic_entropy (ι := Outcome) (by decide) p
    (fun i => hp i ▸ hmin i.1 i.2) hmax hs hsq
  simpa only [S, Fintype.sum_prod_type, prob_projector, p, amplitudes] using H

end PN4



