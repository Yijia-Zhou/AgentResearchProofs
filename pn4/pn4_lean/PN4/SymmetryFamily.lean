import PN4.SymmetryCenter

namespace PN4.Symmetry
open PN4.Equality
noncomputable section

private def ortho (op : Op) (x y : I5) : Prop :=
  sum5 (fun j => mul (kernel op x j) (conj (kernel op y j))) = scalar (if x=y then 5 else 0)
private instance (op x y) : Decidable (ortho op x y) := inferInstanceAs (Decidable (_ = _))

private theorem ortho_all (op : Op) : ∀ x y, ortho op x y := by
  cases op with
  | phase a k => exact (by decide +kernel : ∀ a k x y, ortho (.phase a k) x y) a k
  | affine s t => exact (by decide +kernel : ∀ s t x y, ortho (.affine s t) x y) s t
  | fourier => decide +kernel

private theorem orthonormal (op : Op) (x y : I5) :
    (∑ j, (ev (kernel op x j)/(Real.sqrt 5 : ℂ)) *
      star (ev (kernel op y j)/(Real.sqrt 5 : ℂ))) = if x=y then 1 else 0 := by
  have he := congrArg ev (ortho_all op x y)
  simp only [ev_sum5,ev_mul,ev_conj,ev_scalar] at he
  have hs : (Real.sqrt 5:ℂ)*(Real.sqrt 5:ℂ)=5 := by exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ)≤5)
  simp only [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, ← Finset.sum_div,hs]
  change (∑ j, ev (kernel op x j) * star (ev (kernel op y j)))/5 = _
  rw [he]
  split <;> norm_num

theorem apply_pull (op : Op) (z : Vec) : applyOp op (pull op z) = z := by
  funext x
  simp only [applyOp,pull,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, orthonormal, ite_mul,one_mul,zero_mul]
  simp

private theorem projector_congr (op : Op) {z w : Vec} (e : projector z = projector w) :
    projector (applyOp op z) = projector (applyOp op w) := by
  have H (v : Vec) (x y : I5) : projector (applyOp op v) x y =
      ∑ i, ∑ j, ((ev (kernel op x i)/(Real.sqrt 5 : ℂ)) *
        star (ev (kernel op y j)/(Real.sqrt 5 : ℂ))) * projector v i j := by
    simp only [projector,applyOp,star_sum,star_mul',Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  ext x y
  rw [H,H,e]

private theorem phase_ratio (op : Op) (d : Fin 6) (j k l : I5) :
    ev (integerPhase op d j)*omega^(l+phaseIndex op d k-phaseIndex op d j).val =
    omega^l.val * ev (integerPhase op d k) := by
  have h : ∀ a b l : I5, mul (root a) (root (l+b-a)) = mul (root l) (root b) := by decide +kernel
  have he := congrArg ev (h (phaseIndex op d j) (phaseIndex op d k) l)
  simp only [ev_mul,ev_root] at he
  simp only [integerPhase,ev_smul,ev_root]
  split <;> norm_num <;> first | linear_combination he | linear_combination -he

private theorem proj_scalar (s : ℂ) (hs : Complex.normSq s = 1) (v : Vec) :
    projector (fun x => s*v x) = projector v := by
  have hh : star s * s = 1 := by simpa [← Complex.normSq_eq_conj_mul_self,Complex.star_def] using
    (show (Complex.normSq s : ℂ) = 1 by exact_mod_cast hs)
  ext x y
  simp only [projector,star_mul']
  linear_combination (v x*star (v y))*hh

theorem sorted_mem (b : Option I5) (j k l : I5) (hjk : j≠k) :
    projector (candidate b j k l) ∈ family := by
  rcases lt_or_gt_of_ne hjk with h | h
  · exact ⟨b,j,k,l,h,rfl⟩
  · refine ⟨b,k,j,-l,h,?_⟩
    have hi : ∀ l : I5, mul (root l) (root (-l)) = scalar 1 := by decide +kernel
    have hi' := congrArg ev (hi l)
    simp only [ev_mul,ev_root,ev_scalar,Int.cast_one] at hi'
    have hw : Complex.normSq omega = 1 := by rw [← Complex.sq_norm]; simp [omega,Complex.norm_exp]
    have H : candidate b j k l = fun x => -(omega^l.val)*candidate b k j (-l) x := by
      funext x
      unfold candidate
      rw [mul_div_assoc']
      congr 1
      linear_combination -(col b j x)*hi'
    rw [H]
    apply proj_scalar
    simp [hw,map_pow]

theorem apply_candidate_mem (op : Op) (b : Option I5) (j k l : I5) (hjk : j≠k) :
    projector (applyOp op (candidate b j k l)) ∈ family := by
  obtain ⟨d,rfl⟩ : ∃ d, basis d = b := by cases b with
    | none => exact ⟨0,rfl⟩
    | some a => exact ⟨a.succ,by simp [basis]⟩
  let L := l + phaseIndex op d k - phaseIndex op d j
  have H : applyOp op (candidate (basis d) j k l) = fun x =>
      ev (integerPhase op d j) * candidate (basis (targetBasis op d)) (targetIndex op d j) (targetIndex op d k) L x := by
    funext x
    rw [actCandidate,candidate,mul_div_assoc']
    congr 1
    linear_combination col (basis (targetBasis op d)) (targetIndex op d k) x * phase_ratio op d j k l
  rw [H,proj_scalar _ (phase_abs _ _ _) _]
  apply sorted_mem
  exact fun e => hjk ((index_bijective op d).1 e)

theorem nonfamily_pull (op : Op) (z : Vec) (h : projector z ∉ family) :
    projector (pull op z) ∉ family := by
  rintro ⟨b,j,k,l,hjk,e⟩
  have H := projector_congr op e
  rw [apply_pull] at H
  exact h (H ▸ apply_candidate_mem op b j k l hjk.ne)

#print axioms nonfamily_pull
end
end PN4.Symmetry
