import PN4.ReferenceCap
import PN4.SymmetryCenter

namespace PN4

theorem candidate_mass (b : Option I5) (j k l : I5) (hjk : j<k) :
    mass (candidate b j k l) = 1 := by
  have hd := (Equality.all_family_attain (show projector (candidate b j k l) ∈ family from
    ⟨b,j,k,l,hjk,rfl⟩)).1.2
  rw [proj_trace] at hd; exact_mod_cast hd

/-- Quantitative closed local bound for every one of the 300 centres. -/
theorem closed_cap (b : Option I5) (j k l : I5) (hjk : j<k) (z : Vec) (hz : mass z=1)
    (ht : 1-Complex.normSq (amp (candidate b j k l) z) ≤ 1/90) :
    (14/100)*(1-Complex.normSq (amp (candidate b j k l) z)) ≤
      (S (projector z)-V5)*Real.log 2 := by
  obtain ⟨U,hU⟩ := Symmetry.reduceCenter b j k l hjk
  obtain ⟨he,hm,hc⟩ := hU z
  change amp Local.centre (U z) = _ at hc
  rw [← hc, ← he]; exact reference_cap _ (hm.trans hz) (hc ▸ ht)

/-- Equality on the whole closed cap is equivalent to equality of projectors. -/
theorem closed_cap_equality (b : Option I5) (j k l : I5) (hjk : j<k) (z : Vec) (hz : mass z=1)
    (ht : 1-Complex.normSq (amp (candidate b j k l) z) ≤ 1/90) :
    S (projector z) = V5 ↔ projector z = projector (candidate b j k l) := by
  have hm := candidate_mass b j k l hjk
  constructor
  · intro h
    have hc := closed_cap b j k l hjk z hz ht
    rw [h,sub_self,zero_mul] at hc
    apply unit_overlap hz hm
    have hle := cauchy_mass (candidate b j k l) z
    rw [hm,hz,one_mul] at hle; linarith
  · intro h; rw [h]; exact (Equality.all_family_attain ⟨b,j,k,l,hjk,rfl⟩).2

end PN4
