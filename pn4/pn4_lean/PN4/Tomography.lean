module
public import PN4.Moments
import Mathlib.Tactic

public noncomputable section
namespace PN4
open Finset
open scoped ComplexOrder

private def weight (b : Option I5) (j x y : I5) : ℂ := star (col b j x) * col b j y
private def reading (A : Mat) (b : Option I5) (j : I5) : ℂ :=
  ∑ x, ∑ y, A x y * weight b j x y

private theorem reading_eq (A : Mat) (b : Option I5) (j : I5) : reading A b j =
    ∑ x, ∑ y, star (col b j x) * A x y * col b j y := by
  simp [reading, weight, mul_left_comm, mul_comm]

private theorem reading_nonneg {A : Mat} (h : A.PosSemidef) (b : Option I5) (j : I5) :
    0 ≤ reading A b j := by
  rw [reading_eq]
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    using h.dotProduct_mulVec_nonneg (col b j)

theorem prob_nonneg {A : Mat} (h : A.PosSemidef) (b : Option I5) (j : I5) :
    0 ≤ prob A b j := by
  simpa [prob, reading_eq] using (Complex.nonneg_iff.mp (reading_nonneg h b j)).1

private theorem ofReal_prob {A : Mat} (h : A.PosSemidef) (b : Option I5) (j : I5) :
    (prob A b j : ℂ) = reading A b j := by
  apply Complex.ext
  · simp [prob, reading_eq]
  · exact (Complex.nonneg_iff.mp (reading_nonneg h b j)).2

private theorem swap_four {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Reconstruct each entry from the 30 physical probabilities and the trace. -/
theorem reconstruction {A : Mat} (h : A.PosSemidef) (u v : I5) :
    (∑ b, ∑ j, (prob A b j : ℂ) * (star (col b j v) * col b j u)) =
    (if u=v then A.trace else 0) + A u v := by
  simp_rw [ofReal_prob h]
  change (∑ b, ∑ j, reading A b j * weight b j v u) = _
  simp only [reading, Finset.sum_mul]
  rw [swap_four (fun b j x y => A x y * weight b j x y * weight b j v u)]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  change (∑ x, ∑ y, A x y * (∑ b, ∑ j, star (col b j x) * col b j y *
    (star (col b j v) * col b j u))) = _
  simp_rw [fourthMoment, mul_add, Finset.sum_add_distrib]
  by_cases huv : u=v
  · subst v
    simp [ite_and, mul_ite, Matrix.trace, Matrix.diag_apply, eq_comm]
  · simp [huv, Ne.symm huv, ite_and, mul_ite, eq_comm]

theorem density_ext {A B : Mat} (ha : IsDensity A) (hb : IsDensity B)
    (he : ∀ b j, prob A b j = prob B b j) : A = B := by
  ext u v
  have h := reconstruction ha.1 u v
  simp_rw [he] at h
  rw [reconstruction hb.1, ha.2, hb.2] at h
  exact (add_left_cancel h).symm

end PN4

