import PN4.BankGlue
import PN4.LocalCapDataCalibrated
import PN4.LocalPackedSpec

namespace PN4.BankGlue
open Certificate Local.CapBoxes Local.CapBoxData
set_option maxHeartbeats 600000
attribute [local irreducible] BoxSafe V5 S chartState family contains overlap ray rows labels
  packedBox packedRow Local.PackedCap.check verify

private theorem capRecordSafe (p : Nat) (ok : Local.PackedCap.check rows p = true) :
    BoxSafe (List.ofFn (packedBox p)) := by
  unfold BoxSafe
  intro x hx _ hf
  have accepted : verify rows p = true := (packed_eq rows p).symm.trans ok
  have h : 0 ≤ 1-overlap (ray (labels (packedRow p))) x ∧
      1-overlap (ray (labels (packedRow p))) x ≤ 1/90 :=
    verified_sound (rows := rows) (labels := labels) (p := p) (x := x) bound_rows accepted hx
  exact capLeaf_strict (x := x) (labels (packedRow p)) h.2 hf

def capSlice (src : List Nat) (ok : src.all (Local.PackedCap.check rows) = true) (start size : Nat) : Checked :=
  slice src (fun p : Nat => List.ofFn (packedBox p))
    (fun p hp => capRecordSafe p ((List.all_eq_true (l := src) (p := Local.PackedCap.check rows)).mp ok p hp))
    start size

end PN4.BankGlue
