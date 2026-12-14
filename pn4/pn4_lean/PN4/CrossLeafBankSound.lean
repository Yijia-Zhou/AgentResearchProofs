import PN4.CrossLeafBatchSound
import PN4.CrossWordSound
import CrossWeightTable

namespace PN4.CrossLeaf.WordCode
attribute [local irreducible] PN4.BoxSafe Full.atBox

/-- A successful call checks the full closed rectangle in each occupied slot. -/
theorem check_safe {n : Nat} {mids widths : List Nat} {radius : Nat}
    (ok : check n mids widths radius = true) (i : Fin n) :
    PN4.BoxSafe (Full.atBox n mids widths i) := by
  let w := fun k => (weight k).toNat
  have hom : Full.WeightHom weightWord w n := by
    refine ⟨fun ix h => weightWord_pack ix (fun j => (h j).2.trans_lt (by decide)),?_⟩
    intro k _ hk
    exact (weight_small (hk.trans_lt (by decide))).trans (by decide)
  have aux (v : Nat) : Int.ofNat (Int.ofNat v).toNat = Int.ofNat v := rfl
  have hw (k : Nat) : (w k : Int) = weight k := aux (run scalar cubic [k])
  apply Full.runBatch_safe weightWord w n mids widths radius hom _ ok i
  intro k hlo hhi
  rw [hw]
  exact calibrated hlo hhi

#print axioms check_safe
end PN4.CrossLeaf.WordCode
