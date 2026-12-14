import PN4.Mixed
import PN4.EqualityFamily

namespace PN4
attribute [local irreducible] S V5

/-- A rank-at-least-two state has strictly more entropy than some physical pure state. -/
theorem lower_pure_of_rank_ge_two {A : Mat} (hA : IsDensity A) (hr : 2 ≤ A.rank) :
    ∃ c : Vec, IsDensity (projector c) ∧ S (projector c) < S A := by
  by_contra! h
  obtain ⟨c, hc⟩ := pure_of_minimizer hA h
  have h1 : (projector c).rank ≤ 1 := Matrix.rank_vecMulVec_le c (star c)
  rw [hc] at hr
  omega

theorem strict_of_rank_ge_two (hb : GlobalBound) {A : Mat} (hA : IsDensity A) (hr : 2 ≤ A.rank) :
    V5 < S A := by
  obtain ⟨c, hc, hlt⟩ := lower_pure_of_rank_ge_two hA hr
  exact lt_of_le_of_lt (hb _ hc) hlt

theorem reference_attains :
    IsDensity (projector (candidate none 0 1 0)) ∧ S (projector (candidate none 0 1 0)) = V5 :=
  Equality.all_family_attain ⟨none, 0, 1, 0, by decide, rfl⟩

end PN4
