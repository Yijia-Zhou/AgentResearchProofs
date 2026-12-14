import PN4.LogGridTable
import PN4.EqualityChecker

namespace PN4.LogGrid
open PN4.Certificate

/-- A supplied row weight can use the once-checked full table. -/
def matchesWeight (w : Weight) : Bool :=
  decide (0 < w.index ∧ w.index ≤ 262144 ∧ w.value = lookup w.index.toNat)

attribute [local irreducible] lookup logCalibrated

theorem matchesWeight_sound {w : Weight} (h : matchesWeight w = true) : logCalibrated w = true := by
  obtain ⟨hlo,hhi,he⟩ := of_decide_eq_true h
  have H := lookup_calibrated w.index.toNat (by omega) (by omega)
  have hW : (⟨(w.index.toNat:ℤ),lookup w.index.toNat⟩ : Weight) = w := by
    cases w with
    | mk index value =>
      simp only [Weight.index,Weight.value] at *
      congr <;> omega
  rwa [hW] at H

attribute [local irreducible] PN4.S PN4.normalized PN4.V5 Certificate.chart
theorem strict_from_table {b : Box} {ws : List Weight} (hb : strictCheck b ws = true)
    (h : ws.all matchesWeight = true) (x : Fin 8 → ℝ) (hx : contains b x) :
    V5 < S (normalized (fun j => chart x j/16384)) :=
  strictCheck_sound hb (fun w hw => matchesWeight_sound (List.all_eq_true.mp h w hw)) x hx

#print axioms strict_from_table
end PN4.LogGrid



