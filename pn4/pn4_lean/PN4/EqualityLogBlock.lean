import PN4.CertificateLog

namespace PN4.Certificate

/-- A block starts at a one-based grid index. Only its integer weights are
    stored, since the consecutive grid indices are reconstructed here. -/
def tableBlockCheck (first : Nat) (values : List Int) : Bool :=
  values.zipIdx.all (fun e => logCalibrated ⟨first+e.2,e.1⟩)

attribute [local irreducible] logCalibrated

theorem tableBlock_lookup {first : Nat} {values : List Int} (H : tableBlockCheck first values = true)
    (j : Fin values.length) :
    logCalibrated ⟨first+j.val, values[j]⟩ = true := by
  have hm : (values[j],j.val) ∈ values.zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?]
    simp
  unfold tableBlockCheck at H
  exact List.all_eq_true.mp H (values[j],j.val) hm

end PN4.Certificate

