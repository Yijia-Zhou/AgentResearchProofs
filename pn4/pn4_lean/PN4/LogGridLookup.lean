import PN4.LogGridGroup0
import PN4.LogGridGroup1
import PN4.LogGridGroup2
import PN4.LogGridGroup3
import PN4.LogGridGroup4
import PN4.LogGridGroup5
import PN4.LogGridGroup6
import PN4.LogGridGroup7
namespace PN4.LogGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def group : Nat → Nat → Array Nat
  | 0 => group0
  | 1 => group1
  | 2 => group2
  | 3 => group3
  | 4 => group4
  | 5 => group5
  | 6 => group6
  | 7 => group7
  | _ => fun _ => #[]
def lookup (ix : Nat) : Int :=
  let n := ix-1
  valueAt (group (n/32768) ((n/2048)%16)) (n%2048)
theorem lookup_nonneg (ix : Nat) : 0 ≤ lookup ix := Int.ofNat_zero_le _
end PN4.LogGrid

