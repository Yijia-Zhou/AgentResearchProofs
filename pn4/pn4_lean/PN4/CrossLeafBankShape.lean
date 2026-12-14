import PN4.BankGlue
import PN4.CrossLeafShapeCore

namespace PN4.CrossLeaf.Full
open PN4.Certificate
attribute [local irreducible] PN4.BoxSafe atBox PN4.StrictFast.unpackBox

private def sliceLane (n start size : Nat) (j : Fin (min size (n-start))) : Fin n :=
  ⟨start+j.val, by have h := j.isLt.trans_le (min_le_right size (n-start)); omega⟩

/-- Decode just the requested lanes. A subtree using the last four lanes of a
    512-leaf module does not traverse the other 508 boxes. -/
def boxSlice (n : Nat) (mids widths : List Nat)
    (h : ∀ i : Fin n, PN4.BoxSafe (atBox n mids widths i)) (start size : Nat) : PN4.BankGlue.Checked where
  boxes := List.ofFn (fun j => atBox n mids widths (sliceLane n start size j))
  sound := by
    intro b hb
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hb
    exact Eq.mp (congrArg PN4.BoxSafe hj) (h (sliceLane n start size j))
/-- An optional bank retains its 256-bit endpoint keys. The alignment compares
    all original integer endpoints in their original order. -/
def alignment (n : Nat) (mids widths : List Nat) (keys : List Nat) : Bool :=
  List.ofFn (atBox n mids widths) == keys.map PN4.StrictFast.unpackBox

theorem alignment_safe {n : Nat} {mids widths keys : List Nat}
    (hc : alignment n mids widths keys = true)
    (h : ∀ i : Fin n, PN4.BoxSafe (atBox n mids widths i)) :
    ∀ q ∈ keys, PN4.BoxSafe (PN4.StrictFast.unpackBox q) := by
  have he : List.ofFn (atBox n mids widths) = keys.map PN4.StrictFast.unpackBox := by
    simpa only [alignment,beq_iff_eq] using hc
  intro q hq
  have hb : PN4.StrictFast.unpackBox q ∈ List.ofFn (atBox n mids widths) := by
    rw [he]
    exact List.mem_map.mpr ⟨q,hq,rfl⟩
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hb
  exact Eq.mp (congrArg PN4.BoxSafe hi) (h i)

end PN4.CrossLeaf.Full


