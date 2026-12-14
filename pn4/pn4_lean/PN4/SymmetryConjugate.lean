import PN4.SymmetryFamily

namespace PN4.Symmetry
open PN4.Equality
noncomputable section

def conjugate (z : Vec) : Vec := fun x => star (z x)
def conjBasis (b : Option I5) := b.map (fun x => -x)
def conjIndex : Option I5 → I5 → I5
  | none, j => j
  | some _, j => -j

private theorem conjroot (n : I5) : star (omega^n.val) = omega^(-n).val := by
  have H : ∀ n : I5, conj (root n) = root (-n) := by decide +kernel
  simpa using congrArg ev (H n)

theorem conjugate_col (b : Option I5) (n x : I5) :
    star (col b n x) = col (conjBasis b) (conjIndex b n) x := by
  have he : ∀ b n x, conj (bare b n x) = bare (conjBasis b) (conjIndex b n) x := by decide +kernel
  have H := congrArg ev (he b n x)
  rw [col_formula,col_formula,star_div₀]
  simp only [ev_conj] at H
  rw [H]
  cases b <;> simp [conjBasis,den,size,Complex.star_def]

theorem conjugate_readout (b : Option I5) (n : I5) (z : Vec) :
    prob (projector (conjugate z)) b n =
    prob (projector z) (conjBasis b) (conjIndex b n) := by
  simp only [prob_projector]
  suffices star (amp (col b n) (conjugate z)) =
      amp (col (conjBasis b) (conjIndex b n)) z by rw [← this]; simp
  simp [amp,conjugate,star_sum,conjugate_col,star_mul',conjBasis,conjIndex]
  <;> cases b <;> simp [conjBasis,conjIndex,mul_comm]

theorem conjugate_entropy (z : Vec) : S (projector (conjugate z)) = S (projector z) := by
  simp only [S,conjugate_readout]
  have hj (b : Option I5) : Function.Bijective (conjIndex b) := (by decide +kernel : ∀ b, Function.Bijective (conjIndex b)) b
  have hb : Function.Bijective conjBasis := by decide +kernel
  have H (b : Option I5) : (∑ j, eta (prob (projector z) (conjBasis b) (conjIndex b j))) =
      ∑ j, eta (prob (projector z) (conjBasis b) j) :=
    (Equiv.ofBijective _ (hj b)).sum_comp (fun j => eta (prob (projector z) (conjBasis b) j))
  simp_rw [H]
  exact (Equiv.ofBijective _ hb).sum_comp (fun b => ∑ j, eta (prob (projector z) b j))

theorem conjugate_mass (z : Vec) : mass (conjugate z) = mass z := by simp [mass,conjugate]

theorem conjugate_candidate (b : Option I5) (j k l : I5) (x : I5) :
    star (candidate b j k l x) = candidate (conjBasis b) (conjIndex b j) (conjIndex b k) (-l) x := by
  simp only [candidate,star_div₀,star_sub,star_mul',conjroot,conjugate_col]
  simp [Complex.star_def]

theorem nonfamily_conjugate (z : Vec) (h : projector z ∉ family) :
    projector (conjugate z) ∉ family := by
  rintro ⟨b,j,k,l,hjk,he⟩
  have hj : ∀ b, Function.Injective (conjIndex b) := by decide +kernel
  have H := sorted_mem (conjBasis b) (conjIndex b j) (conjIndex b k) (-l) (fun e => hjk.ne (hj b e))
  apply h
  have e : projector z = projector (candidate (conjBasis b) (conjIndex b j) (conjIndex b k) (-l)) := by
    funext x y
    have hei := congrArg star (congrFun (congrFun he x) y)
    simp only [projector,conjugate,star_mul',star_star,conjugate_candidate] at hei ⊢
    simpa [mul_comm] using hei
  rw [e]
  exact H
#print axioms nonfamily_conjugate
end
end PN4.Symmetry
