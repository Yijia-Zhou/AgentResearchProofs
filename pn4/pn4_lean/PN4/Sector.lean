import PN4.Equality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

noncomputable section
namespace PN4
private abbrev F := ZMod 5
private abbrev χ := ZMod.stdAddChar (N := 5)

private theorem chi_one : χ 1 = omega := by
  have := ZMod.stdAddChar_coe (N:=5) 1
  simpa [omega] using this

def inSector (z : ℂ) : Prop := 0 ≤ z.re ∧ 4*|z.im| ≤ 3*z.re

/-- Choosing the largest real part among five rotations puts any complex number
in the closed relaxed sector used by the archived checker. Includes zero. -/
theorem rotate_into_sector (z : ℂ) : ∃ k : ZMod 5, inSector (ZMod.stdAddChar k*z) := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun k : F => (χ k*z).re) Finset.univ_nonempty
  refine ⟨k, ?_⟩
  let v := χ k*z
  have hp := hk (1+k) (Finset.mem_univ _)
  have hm := hk (-1+k) (Finset.mem_univ _)
  simp only [AddChar.map_add_eq_mul, chi_one, mul_assoc, AddChar.map_neg_eq_conj] at hp hm
  change (omega*v).re ≤ v.re at hp
  change ((star omega)*v).re ≤ v.re at hm
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add] at hm hp
  have hr := Equality.real_omega
  have hl : 3/10 ≤ omega.re := by
    rw [hr]; have := Real.le_sqrt_of_sq_le (show (11/5:ℝ)^2 ≤ 5 by norm_num); linarith
  have hu : omega.re ≤ 1/3 := by
    rw [hr]; have h : Real.sqrt 5 ≤ 7/3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩; linarith
  have hN : omega.re^2 + omega.im^2 = 1 := by
    have h : Complex.normSq omega = 1 := by rw [← Complex.sq_norm]; simp [omega,Complex.norm_exp]
    simpa [Complex.normSq_apply,sq] using h
  have hi : 14/15 ≤ |omega.im| := by
    have hr2 := sq_le_sq₀ (by linarith : 0 ≤ omega.re) (by norm_num : (0:ℝ) ≤ 1/3) |>.mpr hu
    nlinarith only [sq_abs omega.im, abs_nonneg omega.im,hN,hr2]
  have hv : 0 ≤ v.re := by
    by_contra! h
    nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < 1-omega.re) h]
  have hh : |omega.im*v.im| ≤ (1-omega.re)*v.re := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul] at hh
  exact ⟨hv, by nlinarith only [hh,mul_le_mul_of_nonneg_right hi (abs_nonneg v.im),
      mul_le_mul_of_nonneg_right hl hv]⟩

/-- A single quadratic/linear phase realizes the independently chosen rotations
at coordinates one and two. -/
theorem sectors_simultaneous (z : Vec) : ∃ a k : ZMod 5,
    inSector (ZMod.stdAddChar (a*(1:ZMod 5)^2+k*1) * z 1) ∧
    inSector (ZMod.stdAddChar (a*(2:ZMod 5)^2+k*2) * z 2) := by
  obtain ⟨r,hr⟩ := rotate_into_sector (z 1)
  obtain ⟨s,hs⟩ := rotate_into_sector (z 2)
  obtain ⟨a,k,ha,hk⟩ := (by decide : ∀ r s : F, ∃ a k : F,
    a*1^2+k*1=r ∧ a*2^2+k*2=s) r s
  exact ⟨a,k,ha ▸ hr,hk ▸ hs⟩

end PN4

