import PN4.CrossModelCalibration
import PN4.CrossLeafBatchSound

namespace PN4.CrossLeaf.Full

theorem model_hom (n : Nat) : WeightHom modelWeight scalarModel n := by
  refine ⟨fun f hf => modelWeight_pack f (fun i => (hf i).2.trans_lt (by decide)),?_⟩
  intro ix _ _
  exact (scalarModel_bound ix).trans (by decide : (2:Nat)^24<radix)

/-- Use the same closed-box soundness theorem as WordCode with the calibrated
    scalar values of the coefficient-selection implementation. -/
theorem checkModel_safe_of_segment (cal : ModelSegment 1 262144)
    {n : Nat} {mids widths : List Nat} {radius : Nat}
    (h : checkModel n mids widths radius = true) (i : Fin n) :
    PN4.BoxSafe (atBox n mids widths i) :=
  runBatch_safe modelWeight scalarModel n mids widths radius (model_hom n)
    (fun _ lo hi => model_calibration cal lo hi) h i

end PN4.CrossLeaf.Full
