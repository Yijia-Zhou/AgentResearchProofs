import PN4.CapDecomposition
import PN4.LocalReference

namespace PN4
open Local (centre)

theorem reference_cap (z : Vec) (hz : mass z = 1)
    (ht : 1-Complex.normSq (amp centre z) ≤ 1/90) :
    14/100*(1-Complex.normSq (amp centre z)) ≤ (S (projector z)-V5)*Real.log 2 := by
  have hc : mass centre = 1 := by
    have h := (Equality.state_density Local.origin).2
    change (projector centre).trace = 1 at h
    rw [proj_trace] at h; exact_mod_cast h
  have hn := cauchy_mass centre z
  rw [hz,hc,one_mul] at hn
  rcases lt_or_eq_of_le hn with hp|he
  · obtain ⟨w,hm,hw,hP⟩ := cap_decompose hz hc (sub_pos.mpr hp)
      (by linarith : 1-Complex.normSq (amp centre z) < 1) rfl
    rw [hP]
    exact Local.closed_reference_cap w hw hm _ (by linarith) ht
  · rw [he, unit_overlap hz hc he, show S (projector centre) = V5 from Equality.state_attains Local.origin]
    norm_num

theorem reference_cap_eq_iff (z : Vec) (hz : mass z = 1)
    (ht : 1-Complex.normSq (amp centre z) ≤ 1/90) :
    S (projector z) = V5 ↔ projector z = projector centre := by
  have hc : mass centre = 1 := by
    have h := (Equality.state_density Local.origin).2
    change (projector centre).trace = 1 at h
    rw [proj_trace] at h; exact_mod_cast h
  constructor
  · intro he
    have hl := reference_cap z hz ht
    rw [he,sub_self,zero_mul] at hl
    apply unit_overlap hz hc
    have h := cauchy_mass centre z
    rw [hc,hz,one_mul] at h; linarith
  · intro h; rw [h]; exact Equality.state_attains Local.origin

end PN4
