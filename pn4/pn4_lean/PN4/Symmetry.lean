import PN4.SymmetryTable
namespace PN4.Symmetry
open PN4.Equality
noncomputable section
def applyOp (op : Op) (z : Vec) : Vec := fun x => ∑ y, (ev (kernel op x y) / (Real.sqrt 5:ℂ)) * z y
def pull (op : Op) (z : Vec) : Vec := fun y => ∑ x, star (ev (kernel op x y) / (Real.sqrt 5:ℂ))*z x

private theorem eval_sc (d : Fin 6) (n x : I5) :
    ev (scaledCol d n x) = (Real.sqrt 5:ℂ)*col (basis d) n x := by
  unfold scaledCol
  cases h : basis d with
  | none => by_cases he : x=n <;> simp [col,he,ev_radical]
  | some v => rw [col_formula]; simp [den,size]; field_simp

theorem column_action (op : Op) (d : Fin 6) (n x : I5) :
    applyOp op (col (basis d) n) x =
      ev (integerPhase op d n) * col (basis (targetBasis op d)) (targetIndex op d n) x := by
  have h := congrArg ev (all_agree op d n x)
  simp only [ev_sum5,ev_mul,eval_sc,ev_radical] at h
  have hs : (Real.sqrt 5:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<5)))
  have hh : (Real.sqrt 5 : ℂ)*(∑ y, ev (kernel op x y)*col (basis d) n y) =
        (Real.sqrt 5:ℂ)*((Real.sqrt 5:ℂ)*(ev (integerPhase op d n)*col (basis (targetBasis op d)) (targetIndex op d n) x)) := by
    simpa only [Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc] using h
  have hc := mul_left_cancel₀ hs hh
  simp only [applyOp,div_mul_eq_mul_div,← Finset.sum_div]
  exact (div_eq_iff hs).2 (by rw [hc]; ring)

theorem amp_pull (op : Op) (u z : Vec) : amp u (pull op z) = amp (applyOp op u) z := by
  simp only [amp,pull,applyOp,star_sum,star_mul',Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem phase_abs (op : Op) (d : Fin 6) (n : I5) : Complex.normSq (ev (integerPhase op d n)) = 1 := by
  have hw : Complex.normSq omega = 1 := by rw [← Complex.sq_norm]; simp [omega,Complex.norm_exp,Complex.div_re]
  simp only [integerPhase,ev_smul,ev_root,map_mul,map_pow,hw,one_pow,mul_one]
  split <;> norm_num

theorem pull_readout (op : Op) (z : Vec) (d : Fin 6) (n : I5) :
    prob (projector (pull op z)) (basis d) n =
    prob (projector z) (basis (targetBasis op d)) (targetIndex op d n) := by
  simp only [prob_projector,amp_pull]
  simp [amp,column_action,star_mul',mul_assoc,← Finset.mul_sum,phase_abs,mul_left_comm]

theorem sumBasis (f : Option I5 → ℝ) : (∑ b, f b) = ∑ d, f (basis d) := by
  simp [Fintype.sum_option,Fin.sum_univ_succ,basis]

theorem pull_entropy (op : Op) (z : Vec) : S (projector (pull op z)) = S (projector z) := by
  rw [S,S,sumBasis,sumBasis (fun b => ∑ j, eta (prob (projector z) b j))]
  simp_rw [pull_readout]
  have h (d : Fin 6) : (∑ j, eta (prob (projector z) (basis (targetBasis op d)) (targetIndex op d j))) =
      ∑ j, eta (prob (projector z) (basis (targetBasis op d)) j) :=
    (Equiv.ofBijective _ (index_bijective op d)).sum_comp (fun j => eta (prob (projector z) (basis (targetBasis op d)) j))
  simp_rw [h]
  exact (Equiv.ofBijective _ (basis_bijective op)).sum_comp (fun d => ∑ j, eta (prob (projector z) (basis d) j))

end
end PN4.Symmetry
