import PN4.EqualityFamily
import PN4.Frame
import PN4.LocalCap

/-! Stationarity at the reference centre, checked exactly in the fifth cyclotomic ring.
Each of the four probability classes separately has the centre as an eigenvector. -/
noncomputable section
namespace PN4.Local
open PN4.Equality
abbrev origin : Label := (0,0,0)
def centre : Vec := candidate none 0 1 0
private def centreBare (x : I5) := coord none 0 1 0 x

private theorem centre_formula (x : I5) : centre x = ev (centreBare x) / (Real.sqrt 2 : ℂ) := by
  simpa [centre,centreBare,den,size] using candidate_formula none 0 1 0 x

private def projectionNumerator (d : Fin 6) (j x : I5) : Cy :=
  let b := basis d
  smul (if d = 0 then 5 else 1)
    (mul (bare b j x) (sum5 fun z => mul (conj (bare b j z)) (centreBare z)))

private theorem projection_eq (d : Fin 6) (j x : I5) :
    ev (projectionNumerator d j x) =
    (5 * (Real.sqrt 2 : ℂ)) * (col (basis d) j x * amp (col (basis d) j) centre) := by
  have hsq := den_sq (basis d)
  have hden : den (basis d) ≠ 0 := by cases h : basis d <;> simp [den,size]
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)
  have hsize : (↑(if d = 0 then (5:Int) else 1) : ℂ) * (den (basis d))^2 = 5 := by
    rw [hsq]
    exact_mod_cast (show ∀ d : Fin 6, (if d = 0 then (5:Int) else 1) * size (basis d) = 5 by decide) d
  have hstar : star (den (basis d)) = den (basis d) := by simp [den]
  simp only [projectionNumerator, ev_smul, ev_mul, ev_sum5,ev_conj,amp,col_formula,centre_formula,
    star_div₀,hstar]
  have hsplit (z : I5) :
      star (ev (bare (basis d) j z)) / den (basis d) * (ev (centreBare z)/(Real.sqrt 2 : ℂ)) =
      (star (ev (bare (basis d) j z))*ev (centreBare z))/(den (basis d)*(Real.sqrt 2 : ℂ)) := by ring
  simp_rw [hsplit]
  rw [← Finset.sum_div]
  field_simp [hden,hs2]
  linear_combination (ev (bare (basis d) j x)*(∑ z, star (ev (bare (basis d) j z))*ev (centreBare z)))*hsize

private def classNumerator (k : Fin 4) (x : I5) : Cy :=
  let f (d : Fin 6) := sum5 fun j =>
    if tag origin d j = k then projectionNumerator d j x else scalar 0
  add (f 0) (sum5 fun d => f d.succ)

private def componentSign (x : I5) : Int := if x = 0 then 1 else if x = 1 then -1 else 0

private theorem checked_class : ∀ k x, classNumerator k x =
    smul (componentSign x) (classNumerator k 0) := by decide +kernel

private theorem class_sum (k : Fin 4) (x : I5) :
    ev (classNumerator k x) = (5*(Real.sqrt 2 : ℂ)) *
      ∑ d : Fin 6, ∑ j : I5, if tag origin d j = k then
        col (basis d) j x * amp (col (basis d) j) centre else 0 := by
  simp only [classNumerator, ev_add, ev_sum5]
  rw [Fin.sum_univ_succ (f := fun d : Fin 6 => ∑ j : I5, if tag origin d j = k then
    col (basis d) j x * amp (col (basis d) j) centre else 0)]
  simp only [mul_add,Finset.mul_sum, mul_ite, mul_zero, apply_ite ev, ev_scalar,
    Int.cast_zero, projection_eq]

private def gradClass (k : Fin 4) : Vec := fun x =>
  ∑ d : Fin 6, ∑ j : I5, if tag origin d j = k then
    col (basis d) j x * amp (col (basis d) j) centre else 0

private theorem class_eigen (k : Fin 4) :
    ∃ z : ℂ, ∀ x, gradClass k x = z*centre x := by
  refine ⟨ev (classNumerator k 0)/5, fun x => ?_⟩
  have h := class_sum k x
  change _ = _*gradClass k x at h
  rw [checked_class k x, ev_smul] at h
  have h0 : centre x = (componentSign x : ℂ)/(Real.sqrt 2 : ℂ) := by
    fin_cases x <;> norm_num [componentSign,centre, candidate,col]
  rw [h0]
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)
  field_simp
  linear_combination -h



private theorem class_orth (k : Fin 4) (w : Vec) (hw : amp centre w = 0) :
    ∑ d : Fin 6, ∑ j : I5, (if tag origin d j = k then
      star (amp (col (basis d) j) centre) * amp (col (basis d) j) w else 0) = 0 := by
  obtain ⟨z, he⟩ := class_eigen k
  have heig : amp (gradClass k) w = 0 := by
    simp only [amp, he,star_mul]
    simp_rw [show ∀ x : I5, star (centre x)*star z*w x = star z*(star (centre x)*w x) by intro; ring]
    rw [← Finset.mul_sum]
    change star z * amp centre w = _
    simp [hw]
  apply Eq.trans _ heig
  conv_rhs =>
    rw [amp]
    simp only [gradClass, star_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : tag origin d j = k
  · simp only [if_pos h,star_mul]
    rw [show amp (col (basis d) j) w = ∑ x : I5, star (col (basis d) j x)*w x by rfl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  · simp [h]

/-- Each probability level has zero first variation in every tangent direction.
Consequently every real weight function of the centre probability is stationary. -/
theorem centre_stationary (weight : ℝ → ℝ) (w : Vec) (hw : amp centre w = 0) :
    ∑ d : Fin 6, ∑ j : I5, weight (prob (projector centre) (basis d) j) *
      (star (amp (col (basis d) j) centre) * amp (col (basis d) j) w).re = 0 := by
  let z d j := star (amp (col (basis d) j) centre) * amp (col (basis d) j) w
  have hprob (d : Fin 6) (j : I5) : prob (projector centre) (basis d) j = value (tag origin d j) :=
    state_readout origin d j
  have hk (k : Fin 4) : ∑ d : Fin 6, ∑ j : I5, (if tag origin d j = k then (z d j).re else 0) = 0 := by
    have h := congrArg Complex.re (class_orth k w hw)
    simpa only [Complex.re_sum,apply_ite Complex.re,Complex.zero_re,z] using h
  calc
    _ = ∑ d : Fin 6, ∑ j : I5, ∑ k : Fin 4, weight (value k) *
        (if tag origin d j = k then (z d j).re else 0) := by simp [z, hprob,mul_ite]
    _ = ∑ k : Fin 4, weight (value k)*(∑ d : Fin 6, ∑ j : I5, if tag origin d j = k then (z d j).re else 0) := by
      simp only [Finset.mul_sum]
      conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = 0 := by simp [hk]

#print axioms centre_stationary

end PN4.Local


