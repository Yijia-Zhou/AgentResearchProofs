module

public import PBE.Terms

@[expose] public section

noncomputable section
namespace PBE

/-- This rule takes a multiplicative derivative as input. It applies when
the value vanishes, including both gradient intermediates on the axis. -/
private theorem weight_slope {u : ℝ → ℝ} {x h : ℝ}
    (hu : HasDerivAt u (u x * h) x) (hn : 1 + u x ≠ 0) :
    HasDerivAt (fun t => weight (u t)) (weight (u x) * comp (u x) * h) x := by
  apply (hu.div (hu.const_add 1) hn).congr_deriv
  change (u x * h * (1 + u x) - u x * (u x * h)) / (1 + u x)^2 = _
  unfold weight comp
  field_simp [hn]
  ring

private theorem comp_slope {u : ℝ → ℝ} {x h : ℝ}
    (hu : HasDerivAt u (u x * h) x) (hn : 1 + u x ≠ 0) :
    HasDerivAt (fun t => comp (u t)) (-comp (u x) * weight (u x) * h) x := by
  apply ((hasDerivAt_const x (1 : ℝ)).div (hu.const_add 1) hn).congr_deriv
  change (0 * (1 + u x) - 1 * (u x * h)) / (1 + u x)^2 = _
  unfold weight comp
  field_simp [hn]
  ring

/-- At fixed s, these are the first two ordinary derivatives in x = log r.
No step uses a reciprocal of Y or Z. -/
theorem gradient_derivatives (x s : ℝ)
    (hP : HasDerivAt (fun t => P (Real.exp t)) (P1 (Real.exp x)) x)
    (hP1 : HasDerivAt (fun t => P1 (Real.exp t)) (P2 (Real.exp x)) x)
    (hX : HasDerivAt (fun t => X (Real.exp t)) (X (Real.exp x) * g1 (Real.exp x)) x)
    (hg : HasDerivAt (fun t => g1 (Real.exp t)) (g2 (Real.exp x)) x) :
    HasDerivAt (fun t => F (Real.exp t) s) (F1 (Real.exp x) s) x ∧
    HasDerivAt (fun t => F1 (Real.exp t) s) (F2 (Real.exp x) s) x := by
  let r := Real.exp x
  have hr : 0 < r := Real.exp_pos x
  have hxpos := X_pos hr
  have hypos := Y_nonneg hr s
  have hzpos := Z_nonneg hr s
  have htpos := T_pos hr s
  have ny : 1 + Y r s ≠ 0 := by positivity
  have nz : 1 + Z r s ≠ 0 := by positivity
  have nt : 1 + T r s ≠ 0 := by positivity
  have hY : HasDerivAt (fun t => Y (Real.exp t) s) (Y r s * j r) x := by
    apply ((hasDerivAt_const x (ve * s^2)).div
      ((Real.hasDerivAt_exp x).mul hX) (mul_ne_zero hr.ne' hxpos.ne')).congr_deriv
    change (0 * (r * X r) - ve * s^2 * (r * X r + r * (X r * g1 r))) /
      (r * X r)^2 = _
    unfold Y j
    field_simp [hr.ne', hxpos.ne']
    ring
  have hm := weight_slope hY ny
  have hExp : HasDerivAt (fun t => 1 + X (Real.exp t)) ((1+X r)*P1 r) x := by
    have eqExp (z : ℝ) : 1 + X z = Real.exp (P z) := by unfold X; ring
    simpa only [eqExp, r, mul_comm] using hP.exp
  have hZ : HasDerivAt (fun t => Z (Real.exp t) s) (Z r s * b r s) x := by
    apply ((hExp.mul hY).mul (hY.const_add 1)).congr_deriv
    change (((1+X r)*P1 r*Y r s + (1+X r)*(Y r s*j r))*(1+Y r s) +
      ((1+X r)*Y r s)*(Y r s*j r)) = _
    unfold Z b m weight
    field_simp [ny]
    ring
  have hw := weight_slope hZ nz
  have hc := comp_slope hZ nz
  have hT : HasDerivAt (fun t => T (Real.exp t) s) (T r s * t1 r s) x := by
    apply (hX.mul hc).congr_deriv
    change X r*g1 r*comp (Z r s) + X r*(-comp (Z r s)*weight (Z r s)*b r s) = _
    unfold T t1 w
    ring
  have hW := weight_slope hT nt
  have hj : HasDerivAt (fun t => j (Real.exp t)) (-(g2 r)) x := hg.const_sub (-1)
  have hb : HasDerivAt (fun t => b (Real.exp t) s) (bDot r s) x := by
    apply (hP1.add (hj.mul (hm.const_add 1))).congr_deriv
    change P2 r + (-(g2 r)*(1+m r s)+j r*(m r s*comp (Y r s)*j r)) = _
    unfold bDot
    ring
  have ht1 : HasDerivAt (fun t => t1 (Real.exp t) s) (t2 r s) x := by
    apply (hg.sub (hw.mul hb)).congr_deriv
    change g2 r - (w r s*comp (Z r s)*b r s*b r s + w r s*bDot r s) = _
    unfold t2
    ring
  constructor
  · apply ((hT.const_add 1).log nt).congr_deriv
    change T r s*t1 r s / (1+T r s) = _
    unfold F1 W weight
    ring
  · apply (hW.mul ht1).congr_deriv
    change W r s*comp (T r s)*t1 r s*t1 r s + W r s*t2 r s = _
    unfold F2
    ring

end PBE
