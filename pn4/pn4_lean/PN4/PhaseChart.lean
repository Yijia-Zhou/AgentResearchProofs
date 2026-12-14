import PN4.Pivot
import PN4.SymmetryCenter
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

namespace PN4
noncomputable section
open Symmetry Equality
def ratios (z : Vec) : Vec := fun x => z x / z 0

theorem normalized_ratios (z : Vec) (hne : z 0 ≠ 0) (hz : mass z = 1) :
    normalized (ratios z) = projector z := by
  have hr : ratios z = (z 0)⁻¹ • z := by funext x; simp [ratios,div_eq_mul_inv,mul_comm]
  rw [hr, normalized, mass_scalar, hz, mul_one]
  have hn : (Complex.normSq (z 0) : ℂ) ≠ 0 := by simp [hne]
  ext x y
  simp only [projector,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul, map_inv₀,
    star_mul,star_invOf,Complex.ofReal_inv,inv_inv]
  rw [Complex.normSq_eq_conj_mul_self]
  simp [hne,Complex.star_def,mul_comm,mul_left_comm,mul_assoc]

private theorem pull_phase_point (a k : I5) (z : Vec) (x : I5) :
    pull (.phase a k) z x = star (omega^(phaseId a k x).val)*z x := by
  have hs : (Real.sqrt 5 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<5)).ne'
  simp [pull,kernel,apply_ite,ite_mul,ev_radical,hs,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

private theorem pull_phase_zero (a k : I5) (z : Vec) : pull (.phase a k) z 0 = z 0 := by
  simp [pull_phase_point,phaseId]
private theorem pull_phase_norm (a k : I5) (z : Vec) (x : I5) :
    Complex.normSq (pull (.phase a k) z x) = Complex.normSq (z x) := by
  have hw : Complex.normSq omega = 1 := by rw [← Complex.sq_norm]; simp [omega,Complex.norm_exp]
  simp [pull_phase_point,map_pow,hw]

private theorem char_eq (t : ZMod 5) : ZMod.stdAddChar t = omega ^ t.val := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply,omega,← Complex.exp_natCast_mul]
  congr 1; push_cast; ring

private def expIndex (a k i : I5) : ZMod 5 := phaseId a k i

set_option maxHeartbeats 1200000 in
theorem phase_sectors (z : Vec) : ∃ a k, inSector (ratios (pull (.phase a k) z) 1) ∧
      inSector (ratios (pull (.phase a k) z) 2) := by
  obtain ⟨r,h₁⟩ := rotate_into_sector (ratios z 1)
  obtain ⟨s,h₂⟩ := rotate_into_sector (ratios z 2)
  obtain ⟨a,k,ha,hk⟩ := (by decide : ∀ r s : ZMod 5, ∃ a k : I5,
    -expIndex a k 1 = r ∧ -expIndex a k 2 = s) r s
  have H (i : I5) : ratios (pull (.phase a k) z) i =
      ZMod.stdAddChar (-expIndex a k i) * ratios z i := by
    rw [ratios, pull_phase_zero, pull_phase_point, AddChar.map_neg_eq_conj,char_eq]
    unfold ratios
    have hv : (expIndex a k i).val = (phaseId a k i).val := rfl
    rw [hv]
    change star (omega ^ _) * _ / _ = star (omega ^ _) * (_ / _)
    ring
  exact ⟨a,k,by rwa [H,ha],by rwa [H,hk]⟩

theorem place_sectors (z : Vec) (hmin : minimalAtFour z)
    (hb : ∀ i : Fin 4, Complex.normSq (z i.castSucc) ≤ Complex.normSq (z 0)) :
    ∃ v, InOrbit z v ∧ minimalAtFour v ∧ measured v (0,4)=measured z (0,4) ∧
      (∀ i : Fin 4, Complex.normSq (v i.castSucc) ≤ Complex.normSq (v 0)) ∧
      inSector (ratios v 1) ∧ inSector (ratios v 2) := by
  obtain ⟨a,k,h₁,h₂⟩ := phase_sectors z
  let op := Op.phase a k
  have he (i) : measured (pull op z) i = measured z (moveLabel op i) := pull_readout op z i.1 i.2
  have h4 : moveLabel op (0,4) = (0,4) := rfl
  refine ⟨pull op z,.pull .refl _, ?_, (he _).trans (congrArg _ h4), ?_, h₁,h₂⟩
  · intro d n; rw [he,he,h4]; exact hmin _ _
  · intro i; simpa [op,pull_phase_norm] using hb i

end
end PN4


