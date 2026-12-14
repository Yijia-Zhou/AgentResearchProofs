import PN4.CrossModelHorner
import PN4.CrossWeightCore
import PN4.LogGridSpec

namespace PN4.CrossLeaf.Full
open PN4.Certificate

/-- Each calibration output word can be shared with the independent packed
    WordCode evaluator. This theorem checks the fast evaluator's own result. -/
def ModelSegment (first n : Nat) : Prop :=
  ∀ j : Fin n, logCalibrated ⟨(first+j.val : Nat),scalarModel (first+j.val)⟩ = true

theorem model_kernelBlock {first n input output : Nat} (range : first+n ≤ 2^19)
    (hinput : WordCode.consecutive n first input = true)
    (hcalc : modelWeight (ops n) input = output)
    (calibrated : WordCode.calibratedWord n first output = true) : ModelSegment first n := by
  intro j
  let f (i : Fin n) := first+i.val
  have hf (i) : f i<2^19 := by dsimp [f];omega
  have hr (i) : f i<radix := (hf i).trans (by decide)
  obtain ⟨sz,digits⟩ := Bool.and_eq_true_iff.mp hinput
  have hi : input<2^(128*n) := of_decide_eq_true sz
  have he : input=pack f := by
    apply slots_ext;intro k
    rw [slot_pack _ hr];split
    next hk => exact beq_iff_eq.mp (List.all_eq_true.mp digits k (List.mem_range.mpr hk))
    next hk =>
      have le : 128*n ≤ 128*k := by omega
      have lt := hi.trans_le (Nat.pow_le_pow_right (by decide) le)
      simp [slot,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt lt]
  rw [he,modelWeight_pack f hf] at hcalc
  have eq := slot_pack (fun i => scalarModel (f i)) (fun i=>(scalarModel_bound _).trans (by decide : 2^24<radix)) j.val
  rw [hcalc,dif_pos j.isLt] at eq
  have h := List.all_eq_true.mp calibrated j.val (List.mem_range.mpr j.isLt)
  rw [eq] at h
  exact LogGrid.valid_sound (ix := first+j.val) (v := (scalarModel (first+j.val):Int)) h

theorem join_model_segments {first n k} (left : ModelSegment first n) (right : ModelSegment (first+n) k) :
    ModelSegment first (n+k) := by
  intro j
  by_cases h : j.val < n
  · exact left ⟨j.val,h⟩
  · have e := right ⟨j.val-n,by omega⟩
    change logCalibrated ⟨(first+n+(j.val-n) : Nat),scalarModel (first+n+(j.val-n))⟩=true at e
    rwa [show first+n+(j.val-n)=first+j.val by omega] at e

theorem model_calibration {i : Nat} (whole : ModelSegment 1 262144) (lo : 1 ≤ i) (hi : i ≤ 262144) :
    logCalibrated ⟨i,scalarModel i⟩ = true := by
  have e := whole ⟨i-1,by omega⟩
  change logCalibrated ⟨(1+(i-1) : Nat),scalarModel (1+(i-1))⟩=true at e
  rwa [show 1+(i-1)=i by omega] at e

#print axioms model_kernelBlock
#print axioms model_calibration
end PN4.CrossLeaf.Full


