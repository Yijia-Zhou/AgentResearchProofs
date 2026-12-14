import MergedAll

open scoped ComplexOrder

namespace PN4.FinalAudit

theorem lower_bound (ρ : Mat) (positive : ρ.PosSemidef) (trace_one : ρ.trace = 1) :
    6 + 5 * h₂ ((5 + Real.sqrt 5) / 10) ≤ S ρ :=
  Archive.MergedAll.global_bound ρ ⟨positive, trace_one⟩

theorem equality (ρ : Mat) (positive : ρ.PosSemidef) (trace_one : ρ.trace = 1) :
    S ρ = V5 ↔ ∃ (b : Option (Fin 5)) (j k l : Fin 5), j < k ∧
      ρ = projector (fun x => (col b j x - omega ^ l.val * col b k x) / (Real.sqrt 2 : ℂ)) :=
  Archive.MergedAll.equality_iff ρ ⟨positive, trace_one⟩

theorem count :
    Set.ncard {ρ : Mat | (ρ.PosSemidef ∧ ρ.trace = 1) ∧ S ρ = V5} = 300 :=
  Archive.MergedAll.equality_count

#check lower_bound
#check equality
#check count
#check Archive.MergedAll.rank_two_strict
#check reference_attains
#print axioms lower_bound
#print axioms equality
#print axioms count
#print axioms Archive.MergedAll.rank_two_strict
#print axioms reference_attains

end PN4.FinalAudit
