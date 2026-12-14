import PN4.RootBox
import PN4.CapDecomposition
import PN4.Symmetry

namespace PN4
noncomputable section
open Symmetry Equality Finset

/-- The original 30-outcome probability whose label is moved to the last coordinate. -/
def measured (z : Vec) (i : Fin 6 × I5) := prob (projector z) (basis i.1) i.2
def minimalAtFour (z : Vec) := ∀ d n, measured z (0,4) ≤ measured z (d,n)
def moveLabel (op : Op) (i : Fin 6 × I5) : Fin 6 × I5 :=
  (targetBasis op i.1, targetIndex op i.1 i.2)

inductive InOrbit (z : Vec) : Vec → Prop
  | refl : InOrbit z z
  | pull {u} (h : InOrbit z u) (op : Op) : InOrbit z (pull op u)
  | conj {u} (h : InOrbit z u) : InOrbit z (fun i => star (u i))

private def permuted (s : Fin 4) (t : I5) := Op.affine s t
private theorem place_at_four (d : Fin 6) (n : I5) :
    ∃ (a k : I5) (s : Fin 4) (t : I5) (fourier : Bool),
      moveLabel (.phase a k)
        (if fourier then moveLabel .fourier (moveLabel (permuted s t) (0,4))
         else moveLabel (permuted s t) (0,4)) = (d,n) := by
  exact (by decide +kernel : ∀ d n, ∃ (a k : I5) (s : Fin 4) (t : I5) (b : Bool),
    moveLabel (.phase a k)
      (if b then moveLabel .fourier (moveLabel (permuted s t) (0,4))
       else moveLabel (permuted s t) (0,4)) = (d,n)) d n

private theorem measured_pull (op : Op) (z : Vec) (i : Fin 6 × I5) :
    measured (pull op z) i = measured z (moveLabel op i) := pull_readout op z i.1 i.2

theorem move_minimum (z : Vec) (hsmall : ∃ d n, measured z (d,n) < 1/49) :
    ∃ v, InOrbit z v ∧ minimalAtFour v ∧ measured v (0,4) < 1/49 := by
  classical
  obtain ⟨⟨d,n⟩,_,H⟩ := univ.exists_min_image (measured z) univ_nonempty
  obtain ⟨a,k,s,t,b,hh⟩ := place_at_four d n
  let z₁ := pull (.phase a k) z
  let z₂ := if b then pull .fourier z₁ else z₁
  let v := pull (permuted s t) z₂
  have he (i) : measured v i = measured z (moveLabel (.phase a k)
      (if b then moveLabel .fourier (moveLabel (permuted s t) i) else moveLabel (permuted s t) i)) := by
    cases b <;> simp [v,z₂,z₁,measured_pull]
  have ho : InOrbit z z₁ := .pull .refl _
  have ho₂ : InOrbit z z₂ := by cases b <;> simp [z₂]; exacts [ho,ho.pull _]
  refine ⟨v,ho₂.pull _,?_,?_⟩
  · intro j l; rw [he, hh, he]; exact H _ (mem_univ _)
  · obtain ⟨i,j,h⟩ := hsmall
    rw [he,hh]; exact (H _ (mem_univ _)).trans_lt h

theorem computational (z : Vec) (j : I5) : measured z (0,j) = Complex.normSq (z j) := by
  simp [measured,basis,prob_projector,amp,col,apply_ite,ite_mul]

/-- A permutation fixing 4 makes coordinate 0 largest among the other four. -/
theorem pivot (z : Vec) (hmin : minimalAtFour z) :
    ∃ v, InOrbit z v ∧ minimalAtFour v ∧ measured v (0,4) = measured z (0,4) ∧
    ∀ i : Fin 4, Complex.normSq (v i.castSucc) ≤ Complex.normSq (v 0) := by
  obtain ⟨m,_,H⟩ := univ.exists_max_image (fun m : Fin 4 => Complex.normSq (z m.castSucc)) univ_nonempty
  have hall : ∀ m : Fin 4, ∃ s : Fin 4, ∃ t : I5, moveLabel (permuted s t) (0,4)=(0,4) ∧
      moveLabel (permuted s t) (0,0)=(0,m.castSucc) ∧
      ∀ i : Fin 4, ∃ j : Fin 4, moveLabel (permuted s t) (0,i.castSucc)=(0,j.castSucc) := by decide
  obtain ⟨s,t,h4,h0,hj⟩ := hall m
  let op := permuted s t
  let v := pull op z
  have he i : measured v i = measured z (moveLabel op i) := measured_pull op z i
  refine ⟨v,.pull .refl _, ?_,(he _).trans (congrArg _ h4),?_⟩
  · intro d k; rw [he,h4,he]; exact hmin _ _
  · intro i
    obtain ⟨j,hj⟩ := hj i
    rw [← computational, ← computational,he,hj,he,h0,computational,computational]
    exact H j (mem_univ _)

end
end PN4

