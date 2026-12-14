import PN4.EqualityVerify
import PN4.EqualityTags

namespace PN4.Equality
noncomputable section
open scoped ComplexOrder

def value : Fin 4 → ℝ := ![0,1/2,(5+Real.sqrt 5)/20,(5-Real.sqrt 5)/20]

theorem value_injective : Function.Injective value := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg 5
  intro x y hxy
  fin_cases x <;> fin_cases y <;> first | rfl | (norm_num [value] at hxy <;> nlinarith)

theorem target_value (t : Fin 4) : (ev (target t)).re = 20 * value t := by
  fin_cases t <;> norm_num [target,value,ev_radical] <;> ring

theorem state_readout (i : Label) (d : Fin 6) (n : I5) :
    prob (state i) (basis d) n = value (tag i d n) := by
  change prob (projector _) _ _ = _
  rw [prob_formula]
  change (ev (numeratorAt i d n)).re / _ = _
  have hs : 2 * (size (basis i.1) : ℝ) * size (basis d) ≠ 0 := by
    cases basis i.1 <;> cases basis d <;> norm_num [size]
  apply (div_eq_iff hs).2
  have h := congrArg (fun u => (ev u).re) (all_agree i d n)
  simp only [ev_smul, Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,
    Int.cast_ofNat,target_value,scaleAt,Int.cast_mul] at h
  norm_num [Complex.mul_im,Complex.mul_re] at h
  linear_combination h / 20

theorem state_injective : Function.Injective state := by
  intro i j h
  apply tag_injective
  funext d n
  apply value_injective
  rw [← state_readout,← state_readout,h]

theorem family_card : family.ncard = 300 := by
  rw [family_range,Set.ncard_range_of_injective state_injective,Nat.card_eq_fintype_card]
  simp [Label,Fintype.card_prod]

private theorem weighted (i : Label) (d : Fin 6) (f : ℝ → ℝ) :
    ∑ n, f (prob (state i) (basis d) n) =
    ∑ t : Fin 4, (spectrum (i.1 == d) t : ℝ) * f (value t) := by
  simp_rw [state_readout]
  calc
    _ = ∑ n, ∑ t : Fin 4, if tag i d n = t then f (value t) else 0 := by simp
    _ = ∑ t : Fin 4, (count i d t : ℝ) * f (value t) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      simp only [count,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      split <;> simp
    _ = _ := by rcases i with ⟨b,p,l⟩; simp only [multiplicities]

private theorem mass (i : Label) (d : Fin 6) : ∑ n, prob (state i) (basis d) n = 1 := by
  have h := weighted i d id
  simp only [id_eq] at h
  rw [h]
  by_cases e : i.1 = d <;> simp [spectrum,e,Fin.sum_univ_succ,value] <;> ring

theorem state_density (i : Label) : IsDensity (state i) := by
  constructor
  · exact Matrix.posSemidef_vecMulVec_self_star _
  · have hp (n : I5) : (prob (state i) (basis 0) n : ℂ) = state i n n := by
      simp [prob,basis,col,state,projector, ← Complex.normSq_eq_conj_mul_self,
        mul_comm, Complex.mul_conj]
    change ∑ n, state i n n = 1
    simp_rw [← hp, ← Complex.ofReal_sum, mass]
    norm_num

private theorem half_eta (x : ℝ) (hx : 0 < x) :
    2 * eta (x/2) = eta x + x := by
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  simp [eta, Real.log_div hx.ne' (by norm_num : (2:ℝ) ≠ 0)]
  field_simp
  ring

private theorem own_entropy : ∑ t : Fin 4, (spectrum true t : ℝ) * eta (value t) = 1 := by
  have h := half_eta 1 (by norm_num)
  norm_num [eta] at h
  simpa [spectrum,value,Fin.sum_univ_succ,eta] using h

private theorem other_entropy : ∑ t : Fin 4, (spectrum false t : ℝ) * eta (value t) =
    1 + h₂ ((5+Real.sqrt 5)/10) := by
  let p : ℝ := (5+Real.sqrt 5)/10
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 0 < 1-p := by dsimp [p]; nlinarith
  change _ = 1 + h₂ p
  simp [spectrum,value,Fin.sum_univ_succ,h₂]
  rw [show (5+Real.sqrt 5)/20 = p/2 by dsimp [p]; ring,
      show (5-Real.sqrt 5)/20 = (1-p)/2 by dsimp [p]; ring]
  rw [show eta 0 = 0 by simp [eta]]
  linarith only [half_eta p hp,half_eta (1-p) hq]

theorem state_attains (i : Label) : S (state i) = V5 := by
  let f : Option I5 → ℝ := fun b => ∑ n, eta (prob (state i) b n)
  change ∑ b, f b = _
  rw [show ∑ b, f b = ∑ d : Fin 6, f (basis d) by
    simp [Fin.sum_univ_succ,Fintype.sum_option,basis]]
  simp only [f,weighted]
  have he (d : Fin 6) : ∑ t : Fin 4, (spectrum (i.1 == d) t : ℝ) * eta (value t) =
      if i.1 = d then 1 else 1+h₂ ((5+Real.sqrt 5)/10) := by
    by_cases h : i.1 = d
    · simp [h,own_entropy]
    · rw [beq_eq_false_iff_ne.mpr h, other_entropy, if_neg h]
  simp_rw [he]
  rcases i with ⟨b,p,l⟩
  fin_cases b <;> norm_num [Fin.sum_univ_succ,V5] <;> ring

theorem all_family_attain {ρ : Mat} (h : ρ ∈ family) : IsDensity ρ ∧ S ρ = V5 := by
  rw [family_range] at h
  obtain ⟨i,rfl⟩ := h
  exact ⟨state_density i,state_attains i⟩

theorem attained : ∃ ρ : Mat, IsDensity ρ ∧ S ρ = V5 :=
  ⟨state (0,0,0), state_density _, state_attains _⟩

end
end PN4.Equality


