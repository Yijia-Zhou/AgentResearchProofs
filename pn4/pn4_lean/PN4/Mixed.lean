module
public import PN4.Tomography
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

public noncomputable section
namespace PN4
open Finset Matrix
open scoped ComplexOrder

private theorem prob_affine (a b : ℝ) (A B : Mat) (k : Option I5) (j : I5) :
    prob (a • A + b • B) k j = a * prob A k j + b * prob B k j := by
  simp only [prob, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, mul_add, add_mul,
    ← mul_assoc, Finset.sum_add_distrib, Complex.add_re]
  congr 1 <;> simp [mul_comm, mul_left_comm, ← Finset.mul_sum] <;> ring

private theorem convex_density : Convex ℝ {A : Mat | IsDensity A} := by
  intro A ha B hb a b h₁ h₂ hab
  change IsDensity A at ha
  change IsDensity B at hb
  refine ⟨(ha.1.smul h₁).add (hb.1.smul h₂), ?_⟩
  simp [ha.2, hb.2, Complex.real_smul, ← Complex.ofReal_add, hab]

private theorem strict_eta : StrictConcaveOn ℝ (Set.Ici 0) eta := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h := Real.strictConcaveOn_negMulLog.2 hx hy hxy ha hb hab
  simp only [Real.negMulLog, smul_eq_mul] at h
  simp only [eta, smul_eq_mul]
  apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2
  field_simp
  linarith

/-- Strict concavity holds on the entire physical state space because the measurements separate it. -/
theorem strictConcave_S : StrictConcaveOn ℝ {A : Mat | IsDensity A} S := by
  refine ⟨convex_density, ?_⟩
  intro A ha B hb hne a b ha' hb' hab
  change IsDensity A at ha
  change IsDensity B at hb
  obtain ⟨k,j,hd⟩ : ∃ k j, prob A k j ≠ prob B k j := by
    by_contra! h
    exact hne (density_ext ha hb h)
  have nonstrict (k j) := strict_eta.concaveOn.2
    (prob_nonneg ha.1 k j) (prob_nonneg hb.1 k j) ha'.le hb'.le hab
  have strict := strict_eta.2 (prob_nonneg ha.1 k j) (prob_nonneg hb.1 k j) hd ha' hb' hab
  simp only [S, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, prob_affine]
  apply Finset.sum_lt_sum (fun k _ => Finset.sum_le_sum fun j _ => nonstrict k j)
  exact ⟨k, mem_univ _, Finset.sum_lt_sum (fun j _ => nonstrict k j) ⟨j, mem_univ _, strict⟩⟩

/-- Finite spectral mixture of trace-one positive rank-one outer products. -/
theorem spectralMixture {A : Mat} (ha : IsDensity A) :
    ∃ (w : I5 → ℝ) (c : I5 → Vec), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, IsDensity (projector (c i))) ∧ A = ∑ i, w i • projector (c i) := by
  let H := ha.1.isHermitian
  let U : Mat := H.eigenvectorUnitary
  refine ⟨H.eigenvalues, fun i x => U x i, ha.1.eigenvalues_nonneg, ?_, ?_, ?_⟩
  · have h := H.trace_eq_sum_eigenvalues
    rw [ha.2] at h
    simpa using congrArg Complex.re h.symm
  · intro i
    refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
    have hu : (star U * U) i i = 1 := by
      change ((star (H.eigenvectorUnitary : Mat)) * (H.eigenvectorUnitary : Mat)) i i = 1
      simp
    simpa [trace, diag_apply, projector, Matrix.mul_apply, Matrix.star_apply, mul_comm] using hu
  · have h := H.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    conv_lhs => rw [h]
    ext x y
    simp [Matrix.mul_apply, Matrix.diagonal_apply, U, projector, ite_mul,
      Complex.real_smul, mul_comm, mul_left_comm, mul_assoc]

/-- Exact reduction of the desired lower bound to pure density matrices. -/
theorem globalBound_iff_pure : GlobalBound ↔
    ∀ c : Vec, IsDensity (projector c) → V5 ≤ S (projector c) := by
  constructor
  · intro h c hc
    exact h _ hc
  · intro h A ha
    obtain ⟨w,c,hw,hw1,hc,hm⟩ := spectralMixture ha
    rw [hm]
    have hj := strictConcave_S.concaveOn.le_map_sum
      (fun i (_ : i ∈ Finset.univ) => hw i) hw1 (fun i (_ : i ∈ Finset.univ) => hc i)
    apply le_trans _ hj
    calc V5 = ∑ i, w i * V5 := by simp [← Finset.sum_mul, hw1]
         _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (hc i)) (hw i)

/-- Any minimizer among density matrices is pure. The minimum itself is arbitrary. -/
theorem pure_of_minimizer {A : Mat} (ha : IsDensity A)
    (hmin : ∀ c : Vec, IsDensity (projector c) → S A ≤ S (projector c)) :
    ∃ c, A = projector c := by
  classical
  obtain ⟨w,c,hw,hw1,hc,hm⟩ := spectralMixture ha
  let P := fun i => projector (c i)
  have hmem (i) (_ : i ∈ Finset.univ) : P i ∈ {B : Mat | IsDensity B} := hc i
  have h₀ (i) (_ : i ∈ Finset.univ) := hw i
  have hj := strictConcave_S.concaveOn.le_map_sum h₀ hw1 hmem
  have heq : S (∑ i, w i • P i) = ∑ i, w i • S (P i) := by
    apply le_antisymm _ hj
    change S (∑ i, w i • projector (c i)) ≤ _
    rw [← hm]
    calc S A = ∑ i, w i * S A := by simp [← Finset.sum_mul, hw1]
         _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmin _ (hc i)) (hw i)
  have he := (strictConcave_S.map_sum_eq_iff_of_nonneg h₀ hw1 hmem).mp heq
  obtain ⟨k,hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! H
    simp [H] at hw1
  refine ⟨c k, hm.trans ?_⟩
  change (∑ i, w i • P i) = P k
  calc (∑ i, w i • P i) = ∑ i, w i • P k := by
         apply Finset.sum_congr rfl
         intro i _
         by_cases hi : w i = 0
         · simp [hi]
         · rw [he (mem_univ i) hi (mem_univ k) hk]
       _ = _ := by rw [← Finset.sum_smul, hw1, one_smul]

end PN4


