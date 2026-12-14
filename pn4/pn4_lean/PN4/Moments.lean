module
public import PN4.Statement
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

public noncomputable section
namespace PN4
open Finset
private abbrev F := ZMod 5
private abbrev χ := ZMod.stdAddChar (N := 5)

private theorem char_pow (t : F) : χ t = omega ^ t.val := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, omega, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem col_char (a j x : F) :
    col (some a) j x = χ (a*x^2 + j*x) / (Real.sqrt 5 : ℂ) := by
  rw [char_pow]
  change omega ^ _ / _ = omega ^ _ / _
  congr 2
  exact (by decide : ∀ a j x : F, (a.val*x.val^2+j.val*x.val)%5 = (a*x^2+j*x).val) a j x

private theorem star_char (t : F) : star (χ t) = χ (-t) := by
  exact (AddChar.map_neg_eq_conj χ t).symm

private theorem char_orth (d : F) : ∑ j : F, χ (j*d) = if d = 0 then 5 else 0 := by
  simpa using AddChar.sum_mulShift d (ZMod.isPrimitive_stdAddChar 5)

private theorem double_orth (s t : F) :
    (∑ a : F, ∑ j : F, χ (a*s + j*t)) =
      (if s = 0 then 5 else 0) * (if t = 0 then 5 else 0) := by
  simp only [AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul, char_orth]

private theorem quartic_term (a j x y u v : F) :
    star (col (some a) j x) * col (some a) j y *
    (star (col (some a) j u) * col (some a) j v) =
    χ (a * (y^2+v^2-x^2-u^2) + j * (y+v-x-u)) / 25 := by
  have hs : (Real.sqrt 5 : ℂ)^2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hn : (Real.sqrt 5 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 5)
  simp only [col_char, star_div₀, Complex.star_def, Complex.conj_ofReal]
  change star (χ _) / _ * (χ _ / _) * (star (χ _) / _ * (χ _ / _)) = _
  rw [star_char, star_char]
  field_simp
  have he : -(a*x^2+j*x) + (a*y^2+j*y) + (-(a*u^2+j*u) + (a*v^2+j*v)) =
      a*(y^2+v^2-x^2-u^2) + j*(y+v-x-u) := by ring
  have h4 : (Real.sqrt 5 : ℂ)^4 = 25 := by linear_combination ((Real.sqrt 5 : ℂ)^2+5)*hs
  simp only [← he, AddChar.map_add_eq_mul, h4]
  ring

/-- The four-index identity for the complete set of six measurements. -/
theorem fourthMoment (x y u v : I5) :
    (∑ b : Option I5, ∑ j : I5, star (col b j x) * col b j y *
      (star (col b j u) * col b j v)) =
    (if x = y ∧ u = v then 1 else 0) + (if x = v ∧ u = y then 1 else 0) := by
  rw [Fintype.sum_option]
  have hc : (∑ j : I5, star (col none j x) * col none j y *
      (star (col none j u) * col none j v)) =
      if x=y ∧ x=u ∧ x=v then 1 else 0 := by
    rw [Finset.sum_eq_single x]
    · simp [col, apply_ite]
      split_ifs <;> simp_all <;> grind
    · intro j _ hj
      simp [col] <;> grind
    · simp
  rw [hc]
  let s : F := (y:F)^2+(v:F)^2-(x:F)^2-(u:F)^2
  let t : F := (y:F)+(v:F)-(x:F)-(u:F)
  have hq : (∑ a : I5, ∑ j : I5, star (col (some a) j x) * col (some a) j y *
      (star (col (some a) j u) * col (some a) j v)) =
      ∑ a : F, ∑ j : F, χ (a*s + j*t) / 25 := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro j _
    exact quartic_term a j x y u v
  rw [hq]
  simp_rw [← Finset.sum_div]
  rw [double_orth]
  have h : ∀ x y u v : F,
      (y^2+v^2-x^2-u^2 = 0 ∧ y+v-x-u = 0) ↔ ((x=y ∧ u=v) ∨ (x=v ∧ u=y)) := by decide
  have H : (s=0 ∧ t=0) ↔ ((x=y ∧ u=v) ∨ (x=v ∧ u=y)) := h x y u v
  clear h
  split_ifs <;> norm_num at * <;> grind

end PN4




