import PN4.CrossWordSound
import PN4.CrossWeightCore
import PN4.LogGridSpec

namespace PN4.CrossLeaf.WordCode

def Segment (first n : Nat) : Prop :=
  ∀ j : Fin n, Certificate.logCalibrated ⟨(first+j.val : Nat),weight (first+j.val)⟩ = true

theorem joinSegment {first m n : Nat} (a : Segment first m) (b : Segment (first+m) n) :
    Segment first (m+n) := by
  intro i
  by_cases hi : i.val < m
  · exact a ⟨i.val,hi⟩
  · have hb := b ⟨i.val-m,by omega⟩
    change Certificate.logCalibrated ⟨(first+m+(i.val-m) : Nat),weight ((first+m)+(i.val-m))⟩ = true at hb
    rwa [show first+m+(i.val-m) = first+i.val by omega] at hb

theorem calibration_of_segment (s : Segment 1 262144) {i : Nat} (lo : 1 ≤ i) (hi : i ≤ 262144) :
    Certificate.logCalibrated ⟨i,weight i⟩ = true := by
  have h := s ⟨i-1,by omega⟩
  change Certificate.logCalibrated ⟨(1+(i-1) : Nat),weight (1+(i-1))⟩ = true at h
  rwa [show 1+(i-1) = i by omega] at h

theorem kernelBlock {n first x result : Nat}
    (hi : first+n ≤ modulus)
    (inputs : consecutive n first x = true)
    (hcalc : weightWord (Full.ops n) x = result)
    (valid : calibratedWord n first result = true)
    (j : Fin n) : Certificate.logCalibrated ⟨(first+j.val : Nat),weight (first+j.val)⟩ = true := by
  let f (k : Fin n) := first+k.val
  have hsmall (k : Fin n) : f k < modulus := by dsimp [f]; omega
  have hr (k : Fin n) : f k < radix := (hsmall k).trans (by decide)
  obtain ⟨hbound,hdigits⟩ := Bool.and_eq_true_iff.mp inputs
  have hx : x < 2^(128*n) := of_decide_eq_true hbound
  have hin : x = pack f := by
    apply slots_ext
    intro k
    rw [slot_pack _ hr]
    split
    next hk => exact beq_iff_eq.mp (List.all_eq_true.mp hdigits k (List.mem_range.mpr hk))
    next hk =>
      have hle : 128*n ≤ 128*k := by omega
      have hlt := hx.trans_le (Nat.pow_le_pow_right (by decide) hle)
      simp [slot,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt hlt]
  rw [hin,weightWord_pack f hsmall] at hcalc
  have hout := slot_pack (fun k => (weight (f k)).toNat)
    (fun k => (weight_small (hsmall k)).trans (by decide : modulus < radix)) j.val
  rw [hcalc,dif_pos j.isLt] at hout
  have hv := List.all_eq_true.mp valid j.val (List.mem_range.mpr j.isLt)
  rw [hout] at hv
  change LogGrid.valid (first+j.val) (Int.ofNat (weight (first+j.val)).toNat) = true at hv
  have aux (z : Nat) : Int.ofNat (Int.ofNat z).toNat = Int.ofNat z := rfl
  have hw (k : Nat) : Int.ofNat (weight k).toNat = weight k := aux (run scalar cubic [k])
  rw [hw] at hv
  exact LogGrid.valid_sound (ix := first+j.val) (v := weight (first+j.val)) hv

end PN4.CrossLeaf.WordCode
