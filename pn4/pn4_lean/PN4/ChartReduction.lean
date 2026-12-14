import PN4.PhaseChart
import PN4.SymmetryConjugate
import PN4.Reduction

noncomputable section
set_option maxHeartbeats 1800000
namespace PN4
open Symmetry Equality Finset

def chartVec (x : Fin 8 → ℝ) : Vec := fun i => Certificate.chart x i / 16384
def chartState (x : Fin 8 → ℝ) : Mat := normalized (chartVec x)
def admissible (x : Fin 8 → ℝ) : Prop :=
  (∀ i : Fin 4, Complex.normSq (chartVec x i.castSucc) ≤ 1) ∧
  inSector (chartVec x 1) ∧ inSector (chartVec x 2) ∧
  (∀ b j, prob (chartState x) none 4 ≤ prob (chartState x) b j)
def RootStrict : Prop := ∀ x, Certificate.contains Certificate.root x → admissible x →
    chartState x ∉ family → V5 < S (chartState x)

private theorem surjBasis : Function.Surjective basis := by decide
private theorem minimum_all {z : Vec} (h : minimalAtFour z) (b j) :
    prob (projector z) none 4 ≤ prob (projector z) b j := by
  obtain ⟨d,rfl⟩ := surjBasis b
  exact h d j

private theorem orbit_props {z v : Vec} (h : InOrbit z v) :
    mass v = mass z ∧ S (projector v) = S (projector z) ∧ (projector z ∉ family → projector v ∉ family) := by
  induction h with
  | refl => simp
  | pull h op ih => exact ⟨(pull_mass _ _).trans ih.1,(pull_entropy _ _).trans ih.2.1,
      fun hn => nonfamily_pull op _ (ih.2.2 hn)⟩
  | conj h ih => exact ⟨(conjugate_mass _).trans ih.1,(conjugate_entropy _).trans ih.2.1,
      fun hn => nonfamily_conjugate _ (ih.2.2 hn)⟩

private theorem orient (z : Vec) : ∃ v, InOrbit z v ∧
    (∀ i, Complex.normSq (v i) = Complex.normSq (z i)) ∧
    (minimalAtFour z → minimalAtFour v) ∧ 0 ≤ (ratios v 1).im ∧
    (∀ i, inSector (ratios z i) → inSector (ratios v i)) := by
  by_cases hi : 0 ≤ (ratios z 1).im
  · exact ⟨z,.refl,fun _ => rfl,id,hi,fun _ => id⟩
  refine ⟨conjugate z, .conj .refl,by simp [conjugate],?_,?_,?_⟩
  · intro h d j
    change prob (projector (conjugate z)) none 4 ≤ prob (projector (conjugate z)) (basis d) j
    rw [conjugate_readout,conjugate_readout]; exact minimum_all h _ _
  · have hh : ratios (conjugate z) 1 = star (ratios z 1) := by simp [ratios,conjugate,star_div₀]
    rw [hh]; simpa using le_of_not_ge hi
  · intro i hs
    have hh : ratios (conjugate z) i = star (ratios z i) := by simp [ratios,conjugate,star_div₀]
    simpa [hh,inSector] using hs

theorem chartRepresentative (z : Vec) (hz : IsDensity (projector z)) (hf : projector z ∉ family)
    (hs : ∃ b j, prob (projector z) b j < 1/49) :
    ∃ x, Certificate.contains Certificate.root x ∧ admissible x ∧
      chartState x ∉ family ∧ S (chartState x) = S (projector z) ∧ prob (chartState x) none 4 < 1/49 := by
  obtain ⟨b,j,hj⟩ := hs
  obtain ⟨d,rfl⟩ := surjBasis b
  obtain ⟨z₁,o₁,m₁,s₁⟩ := move_minimum z ⟨d,j,hj⟩
  obtain ⟨z₂,o₂,m₂,s₂,p₂⟩ := pivot z₁ m₁
  obtain ⟨z₃,o₃,m₃,s₃,p₃,q₁,q₂⟩ := place_sectors z₂ m₂ p₂
  obtain ⟨v,o₄,hv,mv,hi,qv⟩ := orient z₃
  have hmin := mv m₃
  have hp (i : Fin 4) : Complex.normSq (v i.castSucc) ≤ Complex.normSq (v 0) := by
    rw [hv,hv]; exact p₃ i
  have hov := orbit_props o₁; have hov₂ := orbit_props o₂
  have hov₃ := orbit_props o₃; have hov₄ := orbit_props o₄
  have hm : mass v = 1 := by
    rw [hov₄.1,hov₃.1,hov₂.1,hov.1]; exact_mod_cast (proj_trace z) ▸ hz.2
  have h0 : v 0 ≠ 0 := by
    intro he
    have hh (i : Fin 4) : Complex.normSq (v i.castSucc) = 0 := by
      apply le_antisymm _ (Complex.normSq_nonneg _); simpa [he] using hp i
    have h4 := hmin 0 0
    rw [computational,computational,he] at h4
    have hall (i : I5) : Complex.normSq (v i) = 0 := by
      refine Fin.lastCases ?_ hh i
      apply le_antisymm _ (Complex.normSq_nonneg _); simpa using h4
    simp [mass,hall] at hm
  let r := ratios v
  have hr : r 0 = 1 := div_self h0
  have hstate := normalized_ratios v h0 hm
  have hunit (i : Fin 4) : Complex.normSq (r i.castSucc) ≤ 1 := by
    simp only [r,ratios,map_div₀]; exact (div_le_one (lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (by simpa using h0)))).mpr (hp i)
  have hsm : prob (normalized r) none 4 < 1/49 := by
    rw [hstate]; change measured v (0,4) < _
    rw [computational,hv,← computational,s₃,s₂]; exact s₁
  have hroot := root_contains r hr (hunit 1) (hunit 2) (hunit 3) (qv 1 q₁) (qv 2 q₂) hi hsm
  have hvect : chartVec (ticksOf r) = r := by
    funext i
    simp [chartVec, chart_ticksOf r hr]
  have hP : chartState (ticksOf r) = projector v := by rw [chartState,hvect]; exact hstate
  refine ⟨ticksOf r,hroot,?_,hP ▸ hov₄.2.2 (hov₃.2.2 (hov₂.2.2 (hov.2.2 hf))),?_⟩
  · unfold admissible; rw [hvect,hP]
    exact ⟨hunit,qv 1 q₁,qv 2 q₂,minimum_all hmin⟩
  · refine ⟨?_,?_⟩
    · exact (congrArg S hP).trans (hov₄.2.1.trans (hov₃.2.1.trans (hov₂.2.1.trans hov.2.1)))
    · simpa only [chartState,hvect] using hsm

end PN4

