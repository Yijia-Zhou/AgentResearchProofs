module
public import PN4.Tomography
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public noncomputable section
namespace PN4
open Finset Matrix
open scoped ComplexOrder

def amp (b z : Vec) : ℂ := ∑ x, star (b x) * z x
def mass (z : Vec) : ℝ := ∑ x, Complex.normSq (z x)
private def quad (z : Vec) (A : Mat) : ℂ := ∑ x, ∑ y, star (z x) * A x y * z y

private theorem quad_projector (z u : Vec) :
    quad z (projector u) = (Complex.normSq (amp u z) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [quad, projector, amp, map_sum, map_mul, Complex.star_def, starRingEnd_self_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

private theorem quad_one (z : Vec) : quad z 1 = (mass z : ℂ) := by
  simp [quad, mass, Matrix.one_apply, mul_ite, ite_mul, Complex.normSq_eq_conj_mul_self,
    Complex.star_def]

theorem proj_trace (u : Vec) : (projector u).trace = (mass u : ℂ) := by
  simp [projector, trace, mass, Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]

theorem prob_projector (b : Option I5) (j : I5) (z : Vec) :
    prob (projector z) b j = Complex.normSq (amp (col b j) z) := by
  change (quad (col b j) (projector z)).re = _
  rw [quad_projector]
  suffices star (amp z (col b j)) = amp (col b j) z by
    rw [← this]; simp
  simp [amp, star_sum, mul_comm]

private theorem quad_add (z : Vec) (A B : Mat) : quad z (A+B) = quad z A + quad z B := by
  simp [quad, mul_add, add_mul, Finset.sum_add_distrib]

private theorem quad_smul (z : Vec) (s : ℂ) (A : Mat) : quad z (s • A) = s * quad z A := by
  simp [quad, Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc]

private theorem quad_sum {ι : Type*} (z : Vec) (s : Finset ι) (f : ι → Mat) :
    quad z (∑ i ∈ s, f i) = ∑ i ∈ s, quad z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quad]
  | insert i s hi ih => simp [hi, quad_add, ih]

private theorem quad_frame {A : Mat} (hA : A.PosSemidef) (z : Vec) :
    (∑ b, ∑ j, (prob A b j : ℂ) * (Complex.normSq (amp (col b j) z) : ℂ)) =
    A.trace * mass z + quad z A := by
  have h : (∑ b, ∑ j, (prob A b j : ℂ) • projector (col b j)) = A.trace • 1 + A := by
    ext u v
    simpa [projector, Matrix.one_apply, mul_ite, eq_comm, mul_comm] using reconstruction hA u v
  have e := congrArg (quad z) h
  simpa only [quad_sum, quad_smul, quad_add, quad_one, quad_projector] using e

theorem col_mass (b : Option I5) (j : I5) : mass (col b j) = 1 := by
  cases b with
  | none => simp [mass, col, apply_ite]
  | some a =>
    have hw : Complex.normSq omega = 1 := by
      rw [← Complex.sq_norm]
      simp [omega, Complex.norm_exp]
    simp [mass, col, map_pow, map_div₀, hw, Complex.normSq_ofReal, ← sq, Real.sq_sqrt]

theorem frame_first (z : Vec) :
    (∑ b, ∑ j, Complex.normSq (amp (col b j) z)) = 6 * mass z := by
  have h := quad_frame (A := 1) Matrix.PosSemidef.one z
  have h1 (b j) : prob 1 b j = 1 := by
    change (quad (col b j) 1).re = _
    simp [quad_one, col_mass]
  simp only [h1, Complex.ofReal_one, one_mul, quad_one, Matrix.trace_one, Fintype.card_fin] at h
  have e := congrArg Complex.re h
  simp at e ⊢
  linarith

theorem frame_second (z u : Vec) :
    (∑ b, ∑ j, Complex.normSq (amp (col b j) u) * Complex.normSq (amp (col b j) z)) =
    mass u * mass z + Complex.normSq (amp u z) := by
  have h := quad_frame (A := projector u) (posSemidef_vecMulVec_self_star u) z
  simp only [proj_trace, quad_projector, prob_projector] at h
  exact_mod_cast h

theorem cauchy_mass (u z : Vec) : Complex.normSq (amp u z) ≤ mass u * mass z := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u) (WithLp.toLp 2 z)
  have h2 := sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr h
  simpa [amp, mass, ← Complex.sq_norm, PiLp.inner_apply, RCLike.inner_apply, mul_comm,
    mul_pow, EuclideanSpace.norm_sq_eq] using h2

end PN4


