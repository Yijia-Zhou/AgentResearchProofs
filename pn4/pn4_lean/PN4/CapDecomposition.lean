import PN4.Frame
import Mathlib.Tactic

noncomputable section
namespace PN4
open Finset

theorem amp_self (z : Vec) : amp z z = (mass z : ℂ) := by
  simp [amp, mass, Complex.normSq_eq_conj_mul_self]

theorem mass_scalar (s : ℂ) (z : Vec) : mass (s • z) = Complex.normSq s * mass z := by
  simp [mass, Finset.mul_sum]

theorem amp_scalar (c z : Vec) (s : ℂ) : amp c (s • z) = s * amp c z := by
  simp [amp, Finset.mul_sum, mul_left_comm]

theorem mass_sub_scalar (z c : Vec) (s : ℂ) : mass (z - s • c) =
    mass z + Complex.normSq s * mass c - 2 * (star s * amp c z).re := by
  simp only [mass, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.normSq_sub, map_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  rw [amp, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [Complex.star_def]
  congr 1
  ring

theorem projector_phase {s : ℂ} (hs : Complex.normSq s = 1) (z : Vec) :
    projector (s • z) = projector z := by
  have he : s * star s = 1 := by simpa [Complex.normSq_eq_conj_mul_self, mul_comm] using (congrArg Complex.ofReal hs)
  ext x y
  simp only [projector,Pi.smul_apply,smul_eq_mul,star_mul]
  linear_combination z x * star (z y) * he

private theorem mass_zero {z : Vec} (h : mass z = 0) : z = 0 := by
  funext i
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg (z x))).mp h i (mem_univ i)
  simpa using h'

/-- At unit overlap the rays give exactly the same matrix, including the centre itself. -/
theorem unit_overlap {z c : Vec} (hz : mass z=1) (hc : mass c=1)
    (ht : Complex.normSq (amp c z)=1) : projector z = projector c := by
  have hm := mass_sub_scalar z c (amp c z)
  rw [hz,hc,ht] at hm
  have he (a : ℂ) : (star a*a).re = Complex.normSq a := by simp [Complex.normSq_apply]
  simp only [he, ht] at hm
  have hh : z - amp c z • c = 0 := mass_zero (by linarith)
  rw [sub_eq_zero.mp hh]
  exact projector_phase ht c

/-- Align the global phase and decompose a unit vector into its centre and a
unit vector in the orthogonal complement. -/
theorem cap_decompose {z c : Vec} (hz : mass z=1) (hc : mass c=1) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) (htdef : t = 1-Complex.normSq (amp c z)) :
    ∃ w : Vec, mass w = 1 ∧ amp c w = 0 ∧
      projector z = projector (fun x => (Real.sqrt (1-t) : ℂ)*c x + (Real.sqrt t : ℂ)*w x) := by
  let a := amp c z
  have ha : Complex.normSq a = 1-t := by dsimp [a]; linarith
  have hpos : 0 < 1-t := by linarith
  let s : ℂ := star a / (Real.sqrt (1-t) : ℂ)
  have hsq : (Real.sqrt (1-t))^2 = 1-t := Real.sq_sqrt hpos.le
  have hn : Real.sqrt (1-t) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hn' : (Real.sqrt (1-t) : ℂ) ≠ 0 := by exact_mod_cast hn
  have hs : Complex.normSq s = 1 := by
    simp [s, Complex.normSq_ofReal, ← sq, hsq, ha, hpos.ne']
  let v := s • z
  have hv : mass v = 1 := by simp [v, mass_scalar, hs, hz]
  have hcv : amp c v = (Real.sqrt (1-t) : ℂ) := by
    rw [amp_scalar]
    change star a / _ * a = _
    have hsc : star a * a = ((1-t : ℝ) : ℂ) := by
      rw [← ha, Complex.normSq_eq_conj_mul_self]; rfl
    field_simp
    simpa [← Complex.ofReal_pow, hsq] using hsc
  let q : Vec := v - (Real.sqrt (1-t) : ℂ) • c
  have hq : mass q = t := by
    rw [mass_sub_scalar, hv, hc, hcv]
    simp [Complex.normSq_ofReal, ← sq, ← Complex.ofReal_pow, hsq]
    ring
  have hq' : amp c q = 0 := by
    change amp c (v - _) = _
    calc _ = amp c v - amp c ((Real.sqrt (1-t) : ℂ) • c) := by simp [amp, mul_sub, Finset.sum_sub_distrib]
         _ = 0 := by rw [hcv, amp_scalar, amp_self, hc]; simp
  let w := (Real.sqrt t : ℂ)⁻¹ • q
  have hw : mass w = 1 := by simp [w, mass_scalar, hq, Complex.normSq_ofReal, ← sq, Real.sq_sqrt ht.le, ht.ne']
  refine ⟨w, hw, by simp [w, amp_scalar, hq'], (projector_phase hs z).symm.trans ?_⟩
  change projector v = _
  congr 1
  funext x
  have hnt : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 ht).ne'
  simp [w,q, hnt]

end PN4


