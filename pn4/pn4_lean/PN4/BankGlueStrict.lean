import PN4.BankGlue
import PN4.EqualityGridSound
import PN4.LogGridTable

namespace PN4.BankGlue
open Certificate
set_option maxHeartbeats 600000
attribute [local irreducible] BoxSafe V5 S chartState chartVec normalized family contains
  StrictFast.gridCheck StrictFast.unpackBox LogGrid.lookup

private theorem strictRecordSafe (p : Nat)
    (ok : StrictFast.gridCheck LogGrid.lookup (StrictFast.unpackBox p) = true) :
    BoxSafe (StrictFast.unpackBox p) := by
  unfold BoxSafe
  intro x hx _ _
  unfold chartState chartVec
  exact StrictFast.gridCheck_sound (b := StrictFast.unpackBox p) (x := x)
    LogGrid.lookup LogGrid.lookup_calibrated ok hx

def strictSlice (src : List Nat)
    (ok : src.all (fun p => StrictFast.gridCheck LogGrid.lookup (StrictFast.unpackBox p)) = true)
    (start size : Nat) : Checked :=
  slice src StrictFast.unpackBox
    (fun p hp => strictRecordSafe p ((List.all_eq_true (l := src)
      (p := fun q => StrictFast.gridCheck LogGrid.lookup (StrictFast.unpackBox q))).mp ok p hp))
    start size

end PN4.BankGlue
