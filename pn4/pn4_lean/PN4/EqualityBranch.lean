import PN4.EqualityStrictLeaf
import PN4.CertificateEligible

namespace PN4.Certificate
open Domain

/-- The independent review numbers its geometric reasons 1 through 34. -/
def domainTest (r : Nat) : Option Domain.Test :=
  if r = 0 then none
  else if r ≤ 3 then some (.disk (Fin.ofNat 3 (r-1)))
  else if r ≤ 5 then some (.sector (Fin.ofNat 2 (r-4)))
  else if r ≤ 8 then some (.computational (Fin.ofNat 3 (r-6)))
  else if r = 9 then some .large
  else if r ≤ 34 then some (.column (Fin.ofNat 5 ((r-10)/5)) (Fin.ofNat 5 (r-10)))
  else none

/-- This checker handles subtrees whose terminal nodes are strict or domain
    leaves. Its calibrated weights can be checked once for the whole subtree. -/
noncomputable def strictDomainCheck (b : Box) : Tree → Bool
  | .strict ws _ => strictCheck b ws
  | .cap _ _ => false
  | .domain r _ => (domainTest r).any (Domain.check b)
  | .split j l r => j < 8 && strictDomainCheck (half b j false) l && strictDomainCheck (half b j true) r

attribute [local irreducible] PN4.V5 PN4.S PN4.normalized PN4.mass

theorem strictDomainCheck_sound {b : Box} {t : Tree} (h : strictDomainCheck b t = true)
    (hl : ∀ w ∈ weightsUsed t, logCalibrated w = true) (hb : b.length = 8)
    {x : Fin 8 → ℝ} (hx : contains b x) (ha : Domain.Eligible x) :
    V5 < S (chartState x) := by
  induction t generalizing b with
  | strict ws _ => exact strictCheck_sound h hl x hx
  | cap => contradiction
  | domain r _ =>
    simp only [strictDomainCheck,Option.any_eq_true] at h
    obtain ⟨t,_,h⟩ := h
    exact (Domain.check_excludes h hx ha).elim
  | split j l r ihl ihr =>
    simp only [strictDomainCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain hlx|hrx := closed_split hb ⟨j,h.1.1⟩ hx
    · exact ihl h.1.2 (fun w hw => hl w (List.mem_append_left _ hw)) (by simpa [half] using hb) hlx
    · exact ihr h.2 (fun w hw => hl w (List.mem_append_right _ hw)) (by simpa [half] using hb) hrx

namespace Samples
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Original byte offsets 11 through 33, rooted at depth 17. -/
theorem branch_semantic_check : strictDomainCheck branchBox branchTree = true := by decide +kernel

theorem branch_low_strict {x : Fin 8 → ℝ} (hx : contains branchBox x) (ha : PN4.admissible x)
    (hs : prob (chartState x) none 4 < 1/49) : V5 < S (chartState x) :=
  strictDomainCheck_sound branch_semantic_check (List.all_eq_true.mp branch_weights) (by decide) hx
    (Domain.eligible_of_chart ha hs)

/-- The complementary high-minimum branch removes the small-probability
    hypothesis from the result on this complete source subtree. -/
theorem branch_strict {x : Fin 8 → ℝ} (hx : contains branchBox x) (ha : PN4.admissible x) :
    V5 < S (chartState x) := by
  by_cases hs : prob (chartState x) none 4 < 1/49
  · exact branch_low_strict hx ha hs
  have hall : ∀ b j, 1/49 ≤ prob (chartState x) b j :=
    fun b j => (le_of_not_gt hs).trans (ha.2.2.2 b j)
  have hz : 0 < PN4.mass (chartVec x) := by
    unfold PN4.mass
    apply Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    exact ⟨0, Finset.mem_univ _,by norm_num [chartVec, chart]⟩
  have hd := normalized_isDensity (chartVec x) hz
  unfold chartState at hall ⊢
  rw [normalized_eq_projector] at hd hall ⊢
  exact highMinimum_strict _ hd hall

end Samples
end PN4.Certificate

