import PN4.LocalMatrix

noncomputable section
namespace PN4.Local.CapMatrix
open PN4.Equality

def evalForm (A : Fin 8 → Fin 8 → ℝ) (v : Fin 8 → ℝ) := ∑ i, ∑ j, A i j*v i*v j
private theorem eval_sub (A B) (v) :
    evalForm (fun i j => A i j-B i j) v = evalForm A v - evalForm B v := by
  simp [evalForm,sub_mul,Finset.sum_sub_distrib]
private theorem eval_scale (r : ℝ) (A) (v) :
    evalForm (fun i j => r * A i j) v = r*evalForm A v := by
  simp [evalForm,mul_assoc,Finset.mul_sum]
private theorem eval_sum {ι : Type*} [Fintype ι] (A : ι → Fin 8 → Fin 8 → ℝ) (v) :
    evalForm (fun i j => ∑ k,A k i j) v = ∑ k,evalForm (A k) v := by
  simp only [evalForm,Finset.sum_mul]
  conv_lhs => arg 2;ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
private theorem eval_prod (z : Fin 8 → ℝ) (v) :
    evalForm (fun i j => z i*z j) v = (∑ i,z i*v i)^2 := by
  simp only [evalForm,sq, Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  ring

def Z (z : Fin 8 → ℂ) (v : Fin 8 → ℝ) := ∑ i,z i*(v i:ℂ)
private theorem eval_norm (z : Fin 8 → ℂ) (v) :
    evalForm (fun i j => (star (z i)*z j).re) v = Complex.normSq (Z z v) := by
  have h : Complex.normSq (Z z v) = (star (Z z v) * Z z v).re := by
    simp [Complex.star_def, Complex.mul_re, Complex.normSq_apply]
  rw [h]
  simp only [evalForm, Z,star_sum, star_mul, Complex.star_def,Complex.conj_ofReal,
    Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  simp [Complex.mul_re,Complex.mul_im]
  ring
private theorem eval_dir (a : ℂ) (z : Fin 8 → ℂ) (v) :
    evalForm (fun i j => (star a*z i).re*(star a*z j).re) v = (star a*Z z v).re^2 := by
  rw [eval_prod]
  simp only [Z,Finset.mul_sum, Complex.re_sum,←mul_assoc,Complex.re_mul_ofReal]

private def coords (w : Vec) : Fin 8 → ℝ :=
  ![(w 0).re,(w 0).im,(w 2).re,(w 2).im,(w 3).re,(w 3).im,(w 4).re,(w 4).im]

private theorem tangent_eq (w : Vec) (hw : amp centre w = 0) : w 1 = w 0 := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)
  norm_num [amp,centre,candidate,col,Fin.sum_univ_succ,Complex.star_def] at hw
  field_simp [hs] at hw
  linear_combination -hw
private theorem coords_amp (w : Vec) (hw : w 1 = w 0) (d j) :
    Z (f d j) (coords w) = amp (col (basis d) j) w := by
  simp only [Z, f,direction,coords, amp,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ, hw]
  norm_num [Fin.isValue] 
  have E (z : ℂ) : (z.re:ℂ) + z.im * Complex.I = z := Complex.re_add_im z
  rw [hw]
  linear_combination ((starRingEnd ℂ) (col (basis d) j 0)+(starRingEnd ℂ) (col (basis d) j 1))*E (w 0) +
    (starRingEnd ℂ) (col (basis d) j 2)*E (w 2) + (starRingEnd ℂ) (col (basis d) j 3)*E (w 3) +
    (starRingEnd ℂ) (col (basis d) j 4)*E (w 4)

private theorem coords_mass (w : Vec) (hw : w 1 = w 0) :
    evalForm (fun i j => (metric i j : ℝ)) (coords w) = mass w := by
  simp [evalForm,metric,coords,mass, Complex.normSq_apply,Fin.sum_univ_succ, hw]
  <;> ring

private theorem alpha_relation d j :
    alpha d j = (Real.sqrt 2 : ℂ)*amp (col (basis d) j) centre := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)
  simp [alpha,amp,centre,candidate,col,Fin.sum_univ_succ]
  <;> field_simp <;> ring

def A (d : Fin 6) (j : I5) (w : Vec) := amp (col (basis d) j) w
def D (d : Fin 6) (j : I5) (w : Vec) := (star (A d j centre)*A d j w).re

/-- Matrix witness after pullback to an arbitrary complex tangent vector. -/
theorem tangent_bound (w : Vec) (hw : amp centre w = 0) :
    (shift:ℝ)*mass w ≤ ∑ d : Fin 6, ∑ j : I5,
      ((slopeLow (tag origin d j) : ℝ)*Complex.normSq (A d j w) -
      4*(1+29/200)*(excessHigh (tag origin d j) : ℝ)*(D d j w)^2) := by
  have hc := tangent_eq w hw
  have H := matrix_lower (coords w)
  change 0 ≤ evalForm entry (coords w) at H
  unfold entry at H
  simp_rw [eval_sub,eval_scale,eval_sum,eval_sub,eval_scale,eval_dir,eval_norm,
    coords_amp w hc,coords_mass w hc] at H
  have hs (d j) : (star (alpha d j)*amp (col (basis d) j) w).re^2 = 2*(D d j w)^2 := by
    rw [alpha_relation, star_mul, Complex.star_def,Complex.conj_ofReal]
    unfold D A
    rw [mul_comm _ (Real.sqrt 2 : ℂ), mul_assoc,Complex.re_ofReal_mul,mul_pow,Real.sq_sqrt (by norm_num)]
    rfl
  simp_rw [hs] at H
  have eqn (d : Fin 6) (j : I5) : 2*(1+29/200)*(excessHigh (tag origin d j) : ℝ)*(2*(D d j w)^2) =
      4*(1+29/200)*(excessHigh (tag origin d j) : ℝ)*(D d j w)^2 := by ring
  simp_rw [eqn] at H
  exact sub_nonneg.mp H

end PN4.Local.CapMatrix



