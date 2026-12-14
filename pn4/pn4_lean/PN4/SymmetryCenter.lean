import PN4.Symmetry

namespace PN4.Symmetry
open PN4.Equality
noncomputable section

theorem actCandidate (op : Op) (d : Fin 6) (j k l x : I5) :
    applyOp op (candidate (basis d) j k l) x =
      (ev (integerPhase op d j) * col (basis (targetBasis op d)) (targetIndex op d j) x -
       omega^l.val * (ev (integerPhase op d k) * col (basis (targetBasis op d)) (targetIndex op d k) x))
      / (Real.sqrt 2 : ℂ) := by
  rw [← column_action, ← column_action]
  simp only [candidate,applyOp,mul_div_assoc',mul_sub,Finset.sum_sub_distrib,← Finset.sum_div,
    Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem phaseFirst (l : I5) :
    applyOp (.phase 0 l) (candidate none 0 1 0) = candidate none 0 1 l := by
  funext x
  rw [show (none:Option I5) = basis 0 by rfl,actCandidate]
  simp [integerPhase,negativeSign,phaseIndex,phaseId,targetBasis,targetIndex,basis,candidate, show (Fin.cases none some (1:Fin 6) : Option I5) = some 0 by rfl]

private theorem affinePair (j k l : I5) (hjk : j < k) :
    ∃ (s : Fin 4) (t : I5),
      applyOp (.affine s t) (candidate none 0 1 l) = candidate none j k l := by
  obtain ⟨s,t,ha,hb⟩ : ∃ s t, targetIndex (.affine s t) 0 0 = j ∧
      targetIndex (.affine s t) 0 1 = k :=
    (by decide +kernel : ∀ j k : I5, j < k → ∃ s t, targetIndex (.affine s t) 0 0 = j ∧
      targetIndex (.affine s t) 0 1 = k) j k hjk
  refine ⟨s,t,?_⟩
  funext x
  rw [show (none:Option I5) = basis 0 by rfl,actCandidate,ha,hb]
  simp [integerPhase,negativeSign,phaseIndex,targetBasis,basis,candidate]

private theorem fourierPair (j k l : I5) :
    applyOp .fourier (candidate none j k l) = candidate (some 0) j k l := by
  funext x
  rw [show (none:Option I5) = basis 0 by rfl,actCandidate]
  simp [integerPhase,negativeSign,phaseIndex,targetBasis,targetIndex,basis,candidate, show (Fin.cases none some (1:Fin 6) : Option I5) = some 0 by rfl]

private theorem quadraticPair (a j k l : I5) :
    applyOp (.phase a 0) (candidate (some 0) j k l) = candidate (some a) j k l := by
  funext x
  rw [show some (0:I5) = basis (0:I5).succ by rfl,actCandidate]
  simp [integerPhase,negativeSign,phaseIndex,targetBasis,targetIndex,basis,candidate, show (Fin.cases none some (1:Fin 6) : Option I5) = some 0 by rfl]

theorem pull_mass (op : Op) (z : Vec) : mass (pull op z) = mass z := by
  have h (v : Vec) : (∑ d, ∑ j, prob (projector v) (basis d) j) = 6*mass v := by
    rw [← sumBasis (fun b => ∑ j, prob (projector v) b j)]
    simp only [prob_projector,frame_first]
  have he : (∑ d, ∑ j, prob (projector (pull op z)) (basis d) j) =
      ∑ d, ∑ j, prob (projector z) (basis d) j := by
    simp_rw [pull_readout]
    have H (d : Fin 6) : (∑ j, prob (projector z) (basis (targetBasis op d)) (targetIndex op d j)) =
        ∑ j, prob (projector z) (basis (targetBasis op d)) j :=
      (Equiv.ofBijective _ (index_bijective op d)).sum_comp (fun j => prob (projector z) (basis (targetBasis op d)) j)
    simp_rw [H]
    exact (Equiv.ofBijective _ (basis_bijective op)).sum_comp (fun d => ∑ j, prob (projector z) (basis d) j)
  linarith [h (pull op z), h z]

/-- A specified PN4 centre can always be carried back to the reference centre,
with entropy, total mass and the centre overlap of every input vector preserved. -/
theorem reduceCenter (b : Option I5) (j k l : I5) (hjk : j<k) :
    ∃ U : Vec → Vec, ∀ z,
      S (projector (U z)) = S (projector z) ∧ mass (U z) = mass z ∧
      amp (candidate none 0 1 0) (U z) = amp (candidate b j k l) z := by
  obtain ⟨s,t,h⟩ := affinePair j k l hjk
  cases b with
  | none =>
    refine ⟨fun z => pull (.phase 0 l) (pull (.affine s t) z), fun z => ?_⟩
    simp only [pull_entropy,pull_mass,amp_pull,phaseFirst,h,and_self]
  | some a =>
    refine ⟨fun z => pull (.phase 0 l) (pull (.affine s t) (pull .fourier (pull (.phase a 0) z))), fun z => ?_⟩
    simp only [pull_entropy,pull_mass,amp_pull,phaseFirst,h,fourierPair,quadraticPair,and_self]

#print axioms reduceCenter
end
end PN4.Symmetry
