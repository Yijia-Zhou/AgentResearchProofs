import PN4.CrossLeafBatchSound
import CrossModelTable

namespace PN4.CrossLeaf.Full
attribute [local irreducible] PN4.BoxSafe atBox

theorem checkModel_safe {n : Nat} {mids widths : List Nat} {radius : Nat}
    (ok : checkModel n mids widths radius = true) (i : Fin n) :
    PN4.BoxSafe (atBox n mids widths i) := by
  have hom : WeightHom modelWeight scalarModel n := by
    refine ⟨fun ix h => modelWeight_pack ix (fun j => (h j).2.trans_lt (by decide)),?_⟩
    intro k _ _
    exact (scalarModel_bound k).trans (by decide)
  exact runBatch_safe modelWeight scalarModel n mids widths radius hom
    (fun _ h₁ h₂ => calibrated h₁ h₂) ok i

#check checkModel_safe
#print axioms runBatch_safe
#print axioms checkModel_safe
end PN4.CrossLeaf.Full
