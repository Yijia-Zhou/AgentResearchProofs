import PN4.EqualityChecker

namespace PN4.Certificate.Samples

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] PN4.S PN4.V5 PN4.normalized PN4.mass

def weakWeights := weightsUsed weakStrictTree

theorem weakest_strictCheck : strictCheck weakStrictBox weakWeights = true := by decide +kernel

/-- Rechecked without relying on the margin scalar in the source file. -/
theorem weakStrict_rational : (1/200 : ℚ) ≤
    lowerBox (boxMid weakStrictBox) (boxWidth weakStrictBox)
      (readWeight weakWeights) (boxRad weakStrictBox) := by decide +kernel

theorem weakStrict_gap (x : Fin 8 → ℝ) (hx : contains weakStrictBox x) :
    1/200 ≤ gap (fun j => chart x j / 16384) := by
  have hh := checked_lower weakest_strictCheck (List.all_eq_true.mp weakest_weights) x hx
  have hb := (Rat.cast_le (K := ℝ)).mpr weakStrict_rational
  push_cast at hb
  exact hb.trans hh

/-- The entire closed rectangle at source offset 3,968,636 has strict entropy gap. -/
theorem weakStrict_entropy (x : Fin 8 → ℝ) (hx : contains weakStrictBox x) :
    V5 < S (normalized (fun j => chart x j / 16384)) :=
  strictCheck_sound weakest_strictCheck (List.all_eq_true.mp weakest_weights) x hx

end PN4.Certificate.Samples
