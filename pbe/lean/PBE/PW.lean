module

public import PBE.Base

@[expose] public section

noncomputable section
namespace PBE

/-! All derivatives in this module use the coordinate `x = log r`. -/

private theorem pw_sqrt (x : ℝ) :
    HasDerivAt (fun t => Real.sqrt (Real.exp t)) (Real.sqrt (Real.exp x) / 2) x := by
  apply ((Real.hasDerivAt_exp x).sqrt (Real.exp_pos x).ne').congr_deriv
  have hu := Real.sqrt_pos.2 (Real.exp_pos x)
  field_simp
  nlinarith [Real.sq_sqrt (Real.exp_pos x).le]

private theorem pw_d1 (x : ℝ) :
    HasDerivAt (fun t => d1 (Real.exp t)) ((1/2)*d1 (Real.exp x)) x := by
  apply ((pw_sqrt x).const_mul (2*a*b1)).congr_deriv
  unfold d1
  ring

private theorem pw_d2 (x : ℝ) :
    HasDerivAt (fun t => d2 (Real.exp t)) (d2 (Real.exp x)) x :=
  (Real.hasDerivAt_exp x).const_mul (2*a*b2)

private theorem pw_d3 (x : ℝ) :
    HasDerivAt (fun t => d3 (Real.exp t)) ((3/2)*d3 (Real.exp x)) x := by
  apply (((Real.hasDerivAt_exp x).const_mul (2*a*b3)).mul (pw_sqrt x)).congr_deriv
  dsimp [d3]
  ring

private theorem pw_d4 (x : ℝ) :
    HasDerivAt (fun t => d4 (Real.exp t)) (2*d4 (Real.exp x)) x := by
  apply (((Real.hasDerivAt_exp x).pow 2).const_mul (2*a*b4)).congr_deriv
  dsimp [d4]
  ring

private theorem pw_D_sum (x : ℝ) :
    HasDerivAt (fun t => D (Real.exp t))
      ((1/2)*d1 (Real.exp x) + d2 (Real.exp x) +
        (3/2)*d3 (Real.exp x) + 2*d4 (Real.exp x)) x :=
  (((pw_d1 x).add (pw_d2 x)).add (pw_d3 x)).add (pw_d4 x)

theorem pw_D (x : ℝ) :
    HasDerivAt (fun t => D (Real.exp t)) (mean (Real.exp x) * D (Real.exp x)) x := by
  have hd := (D_pos (Real.exp_pos x)).ne'
  apply (pw_D_sum x).congr_deriv
  unfold mean
  field_simp [hd]
  unfold D
  ring

theorem pw_logD (x : ℝ) :
    HasDerivAt (fun t => Real.log (D (Real.exp t))) (mean (Real.exp x)) x := by
  have hd := (D_pos (Real.exp_pos x)).ne'
  apply ((pw_D x).log hd).congr_deriv
  field_simp

theorem pw_mean (x : ℝ) :
    HasDerivAt (fun t => mean (Real.exp t)) (variance (Real.exp x)) x := by
  have hd := (D_pos (Real.exp_pos x)).ne'
  have hn := (((pw_d2 x).const_mul (1/2)).add (pw_d3 x)).add ((pw_d4 x).const_mul (3/2))
  apply (((hn.div (pw_D_sum x) hd).const_add (1/2))).congr_deriv
  dsimp only [Pi.add_apply]
  unfold variance
  field_simp [hd]
  unfold D
  ring

theorem pw_L (x : ℝ) : HasDerivAt (fun t => L (Real.exp t)) (L1 (Real.exp x)) x := by
  have hd := D_pos (Real.exp_pos x)
  have hmore : 0 < 1 + 1 / D (Real.exp x) := by positivity
  have h := ((hasDerivAt_const x (1:ℝ)).div (pw_D x) hd.ne').const_add 1
  apply (h.log hmore.ne').congr_deriv
  dsimp only [Pi.div_apply]
  unfold L1 comp
  field_simp [hd.ne', (by positivity : (1 + D (Real.exp x)) ≠ 0)]
  ring

theorem pw_L1 (x : ℝ) : HasDerivAt (fun t => L1 (Real.exp t)) (L2 (Real.exp x)) x := by
  have hd := D_pos (Real.exp_pos x)
  have hmore : 0 < 1 + D (Real.exp x) := by positivity
  have h := (hasDerivAt_const x (1:ℝ)).div ((pw_D x).const_add 1) hmore.ne'
  apply (((pw_mean x).neg).mul h).congr_deriv
  dsimp only [Pi.neg_apply, Pi.div_apply]
  unfold L2 comp weight
  field_simp [hmore.ne']
  ring

theorem pw_P (x : ℝ) : HasDerivAt (fun t => P (Real.exp t)) (P1 (Real.exp x)) x := by
  have hz := (Real.hasDerivAt_exp x).const_mul alpha
  apply ((((hz.const_add 1).const_mul pc).mul (pw_L x))).congr_deriv
  dsimp [P1]
  ring

theorem pw_P1 (x : ℝ) : HasDerivAt (fun t => P1 (Real.exp t)) (P2 (Real.exp x)) x := by
  have hz := (Real.hasDerivAt_exp x).const_mul alpha
  apply (((hz.mul (pw_L x)).add ((hz.const_add 1).mul (pw_L1 x))).const_mul pc).congr_deriv
  dsimp [P2]
  ring

theorem pw_X (x : ℝ) :
    HasDerivAt (fun t => X (Real.exp t)) (X (Real.exp x) * g1 (Real.exp x)) x := by
  have hx := (X_pos (Real.exp_pos x)).ne'
  apply (((pw_P x).exp).sub_const 1).congr_deriv
  unfold g1
  have he : Real.exp (P (Real.exp x)) = 1 + X (Real.exp x) := by unfold X; ring
  rw [he]
  field_simp [hx]
  ring

theorem pw_g1 (x : ℝ) : HasDerivAt (fun t => g1 (Real.exp t)) (g2 (Real.exp x)) x := by
  have hx := X_pos (Real.exp_pos x)
  have hmore : 0 < 1 + X (Real.exp x) := by positivity
  have h := ((hasDerivAt_const x (1:ℝ)).div (pw_X x) hx.ne').const_add 1
  apply (h.mul (pw_P1 x)).congr_deriv
  dsimp only [Pi.div_apply]
  unfold g2 g1
  field_simp [hx.ne', hmore.ne']
  ring

end PBE
