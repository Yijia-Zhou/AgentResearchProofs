import PN4.CertificateSamples
import PN4.Statement
import Mathlib.Tactic

namespace PN4.Certificate
noncomputable section

/-- Coordinates are real-valued ticks, so the closed boxes include all nondiagonal
faces and all points between adjacent integer ticks. -/
def contains (b : Box) (x : Fin 8 → ℝ) : Prop :=
  ∀ i, ((b.getD i.val (0,0)).1 : ℝ) ≤ x i ∧ x i ≤ ((b.getD i.val (0,0)).2 : ℝ)

def chart (x : Fin 8 → ℝ) : PN4.Vec :=
  ![(16384:ℂ), ⟨x 0, x 1⟩, ⟨x 2,x 3⟩, ⟨x 4,x 5⟩, ⟨x 6,x 7⟩]

def mass (x : Fin 8 → ℝ) : ℝ := ∑ j, Complex.normSq (chart x j)

theorem mass_eq (x : Fin 8 → ℝ) : mass x =
    16384^2 + (x 0)^2 + (x 1)^2 + (x 2)^2 + (x 3)^2 +
    (x 4)^2 + (x 5)^2 + (x 6)^2 + (x 7)^2 := by
  norm_num [mass, chart, Complex.normSq_apply, Fin.sum_univ_succ]
  <;> ring

theorem mass_pos (x : Fin 8 → ℝ) : 0 < mass x := by
  rw [mass_eq]
  positivity

/-- Squared overlap with a unit centre divided by the norm square of the ray. -/
def overlap (c : PN4.Vec) (x : Fin 8 → ℝ) : ℝ :=
  Complex.normSq (∑ j, star (c j) * chart x j) / mass x

private theorem exact_overlap (x : Fin 8 → ℝ) :
    overlap (PN4.candidate none 0 3 0) x =
    ((16384 - x 4)^2 + (x 5)^2)/(2*mass x) := by
  have h₂ : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hd : Real.sqrt 2 ≠ 0 := by positivity
  have he : (∑ j, star (PN4.candidate none 0 3 0 j) * chart x j) =
      ((16384 : ℂ) - ⟨x 4, x 5⟩) / (Real.sqrt 2 : ℂ) := by
    norm_num [PN4.candidate, PN4.col, chart, Fin.sum_univ_succ, Complex.star_def]
    <;> ring
  rw [overlap, he, map_div₀]
  norm_num [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  field_simp [hd, (mass_pos x).ne']


private theorem bound_square {x b : ℝ} (hl : -b ≤ x) (hu : x ≤ b) : x^2 ≤ b^2 := by
  nlinarith only [mul_nonneg (show 0 ≤ b+x by linarith) (show 0 ≤ b-x by linarith)]

/-- Every real point of the actual closed box at offset 72464 is within the
projective cap of the specified PN4 candidate, including the centre itself. -/
theorem centerCap_distance (x : Fin 8 → ℝ) (hx : contains Samples.centerCapBox x) :
    0 ≤ 1 - overlap (PN4.candidate none 0 3 0) x ∧
    1 - overlap (PN4.candidate none 0 3 0) x ≤ 1/90 := by
  have e0 := hx 0; have e1 := hx 1; have e2 := hx 2; have e3 := hx 3
  have e4 := hx 4; have e5 := hx 5; have e6 := hx 6; have e7 := hx 7
  norm_num [Samples.centerCapBox, List.getD] at e0 e1 e2 e3 e4 e5 e6 e7
  rw [exact_overlap]
  have hden : 0 < 2 * mass x := by positivity [mass_pos x]
  constructor
  · rw [sub_nonneg, div_le_iff₀ hden, mass_eq]
    nlinarith [sq_nonneg (16384+x 4), sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
      sq_nonneg (x 3), sq_nonneg (x 5), sq_nonneg (x 6), sq_nonneg (x 7)]
  · rw [sub_le_comm, le_div_iff₀ hden, mass_eq]
    have b0 : (x 0)^2 ≤ 512^2 := bound_square (by linarith) e0.2
    have b1 : (x 1)^2 ≤ 640^2 := bound_square (by linarith) e1.2
    have b2 : (x 2)^2 ≤ 512^2 := bound_square (by linarith) e2.2
    have b3 : (x 3)^2 ≤ 1280^2 := bound_square (by linarith) (by linarith)
    have b4 : (16384+x 4)^2 ≤ 1024^2 := bound_square (by linarith) (by linarith)
    have b5 : (x 5)^2 ≤ 1024^2 := bound_square (by linarith) (by linarith)
    have b6 : (x 6)^2 ≤ 592^2 := bound_square (by linarith) (by linarith)
    have b7 : (x 7)^2 ≤ 592^2 := bound_square (by linarith) (by linarith)
    have low : 15360^2 ≤ (x 4)^2 := by nlinarith only [e4.2, sq_nonneg (15360+x 4)]
    nlinarith only [b0,b1,b2,b3,b4,b5,b6,b7,low]

/-- The analytic leaf at record 391 forces the fourth normalized computational
probability above the analytic cut. No approximation of the eighth-dimensional box is used. -/
theorem analytic_coordinate (x : Fin 8 → ℝ) (hx : contains Samples.analyticBox x) :
    1/49 ≤ Complex.normSq (chart x 4) / mass x := by
  have e0 := hx 0; have e1 := hx 1; have e2 := hx 2; have e3 := hx 3
  have e4 := hx 4; have e5 := hx 5; have e6 := hx 6; have e7 := hx 7
  norm_num [Samples.analyticBox, List.getD] at e0 e1 e2 e3 e4 e5 e6 e7
  rw [le_div_iff₀ (mass_pos x), mass_eq]
  norm_num [chart, Complex.normSq_apply]
  have b0 : (x 0)^2 ≤ 6144^2 := bound_square (by linarith) (by linarith)
  have b1 : (x 1)^2 ≤ 2560^2 := bound_square (by linarith) (by linarith)
  have b2 : (x 2)^2 ≤ 8192^2 := bound_square (by linarith) (by linarith)
  have b3 : (x 3)^2 ≤ 7680^2 := bound_square (by linarith) (by linarith)
  have b4 : (x 4)^2 ≤ 10240^2 := bound_square (by linarith) (by linarith)
  have b5 : (x 5)^2 ≤ 14336^2 := bound_square (by linarith) (by linarith)
  nlinarith only [b0,b1,b2,b3,b4,b5,e6.2,e7.2,sq_nonneg (2368+x 6), sq_nonneg (3552+x 7)]

#print axioms centerCap_distance
#print axioms analytic_coordinate

end
end PN4.Certificate
