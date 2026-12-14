import PN4.Chart
import PN4.Mixed
import PN4.EqualityFamily

namespace PN4
noncomputable section

/-- Residual pure-state assertion after the verified high-minimum branch and
the evaluation of every candidate. -/
def LowProbabilityStrict : Prop :=
  ∀ z : Vec, IsDensity (projector z) → projector z ∉ family →
    (∃ b j, prob (projector z) b j < 1/49) → V5 < S (projector z)

/-- Exact equivalence with the three original propositions. -/
theorem reduction : (GlobalBound ∧ EqualityClassification ∧ EqualityCount) ↔
    LowProbabilityStrict := by
  constructor
  · rintro ⟨hb,he,_⟩ z hz hnot _
    exact lt_of_le_of_ne (hb _ hz) (fun h => hnot ((he _ hz).mp h.symm))
  · intro hlow
    have hs (z : Vec) (hz : IsDensity (projector z)) (hnot : projector z ∉ family) :
        V5 < S (projector z) := by
      by_cases hm : ∃ b j, prob (projector z) b j < 1/49
      · exact hlow z hz hnot hm
      · push_neg at hm
        exact highMinimum_strict z hz hm
    have hp (z : Vec) (hz : IsDensity (projector z)) : V5 ≤ S (projector z) := by
      by_cases he : projector z ∈ family
      · exact (Equality.all_family_attain he).2.symm.le
      · exact (hs z hz he).le
    have he : EqualityClassification := by
      intro A ha
      constructor
      · intro hA
        obtain ⟨z,rfl⟩ := pure_of_minimizer ha (by simpa only [hA] using hp)
        by_contra hnot
        exact (hs z ha hnot).ne hA.symm
      · exact fun hf => (Equality.all_family_attain hf).2
    refine ⟨globalBound_iff_pure.mpr hp, he, ?_⟩
    have heq : {A : Mat | IsDensity A ∧ S A = V5} = family := by
      ext A
      constructor
      · exact fun ⟨ha,hs⟩ => (he _ ha).mp hs
      · exact Equality.all_family_attain
    simpa only [EqualityCount, heq] using Equality.family_card

end
end PN4
