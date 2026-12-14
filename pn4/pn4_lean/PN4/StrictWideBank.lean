module
public import PN4.StrictWideCore
public import PN4.LogGridLookup
import PN4.StrictWideSound

namespace PN4.StrictWide

private theorem lookup_range (k : Nat) : 0 ≤ LogGrid.lookup k ∧ LogGrid.lookup k < 2^24 := by
  unfold LogGrid.lookup LogGrid.valueAt
  constructor
  · exact Int.natCast_nonneg _
  · exact Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide))

/-- Preserve the original scalar bank interface while reducing its numerical
    part with the packed checker. All equality reasoning is shared by batches. -/
public theorem bankTransfer (batch : List Nat)
    (h : batch.all (fun q => check LogGrid.lookup (StrictFast.unpackBox q)) = true) :
    batch.all (fun q => StrictFast.gridCheck LogGrid.lookup (StrictFast.unpackBox q)) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  rw [←check_eq_grid LogGrid.lookup lookup_range]
  exact List.all_eq_true.mp h q hq

end PN4.StrictWide
