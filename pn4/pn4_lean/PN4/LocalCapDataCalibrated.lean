import PN4.LocalPackedSpec
import PN4.LocalCapDataRows
namespace PN4.Local.CapBoxData
open PN4.Local.CapBoxes
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def labels : Nat → PN4.Equality.Label
  | 10 => (0,2,0)
  | 42 => (2,2,3)
  | 11 => (0,2,1)
  | 7 => (0,1,2)
  | 3 => (0,0,3)
  | 8 => (0,1,3)
  | 14 => (0,2,4)
  | 71 => (5,1,2)
  | 12 => (0,2,2)
  | 13 => (0,2,3)
  | _ => (0,2,0)
theorem bound_rows (i : Nat) : calibrated (labels i) (rows i) = true := by
  unfold labels rows
  split <;> first | decide +kernel | (split <;> first | contradiction | decide +kernel)
end PN4.Local.CapBoxData
