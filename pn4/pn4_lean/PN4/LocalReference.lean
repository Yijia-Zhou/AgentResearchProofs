import PN4.LocalTangent

noncomputable section
namespace PN4.Local
open PN4.Equality CapMatrix
abbrev Idx := Fin 6 × I5
def meas (z : Vec) (i : Idx) := Complex.normSq (A i.1 i.2 z)
def mix (a b : ℂ) (u v : Vec) := fun x => a*u x+b*v x

private theorem right_mix (z u v : Vec) (a b : ℂ) :
    amp z (mix a b u v) = a*amp z u+b*amp z v := by
  simp [amp,mix,Finset.mul_sum,mul_add,mul_left_comm,Finset.sum_add_distrib]
private theorem left_mix (z u v : Vec) (a b : ℂ) :
    amp (mix a b u v) z = star a*amp u z+star b*amp v z := by
  simp [amp,mix,star_add,star_mul,Finset.mul_sum,add_mul,mul_left_comm,mul_assoc,Finset.sum_add_distrib]
private theorem self_amp (z : Vec) : amp z z = (mass z : ℂ) := by
  simp [amp,mass,Complex.normSq_eq_conj_mul_self]
private theorem amp_flip (z w : Vec) : star (amp z w) = amp w z := by
  simp [amp,star_sum,star_mul,mul_comm]

private theorem centre_mass : mass centre = 1 := by
  have h : IsDensity (projector centre) := state_density origin
  exact_mod_cast (proj_trace centre) ▸ h.2

private theorem centre_bessel (w b : Vec) (hw : amp centre w = 0) (hm : mass w = 1)
    (hb : mass b = 1) : Complex.normSq (amp b w) ≤ 1 - Complex.normSq (amp b centre) := by
  let k := amp centre b
  let b' := mix 1 (-k) b centre
  have hk : amp b centre = star k := (amp_flip centre b).symm
  have hbw : amp b' w = amp b w := by simp [b',left_mix,hw]
  have hb' := self_amp b'
  rw [show amp b' b' = amp (mix 1 (-k) b centre) b' by rfl,left_mix] at hb'
  dsimp only [b'] at hb'
  simp only [right_mix, self_amp, hb,centre_mass, ← hk, Complex.ofReal_one, star_one, star_neg,
    one_mul,neg_mul,mul_neg,neg_neg] at hb'
  have hK : Complex.normSq (amp b centre) = (star k*k).re := by
    rw [hk];simp [Complex.normSq_apply]
  have hmass : mass b' = 1-Complex.normSq (amp b centre) := by
    rw [hK]
    have hc : (mass b' : ℂ) = 1-star k*k := by
      rw [← hb',hk]
      change 1 + -(k*star k) + -(star k*(k + -(k*1))) = _
      ring
    exact_mod_cast congrArg Complex.re hc
  simpa only [hbw, hm, mul_one, hmass] using cauchy_mass b' w

private theorem sum_idx {R : Type*} [AddCommMonoid R] (f : Option I5 → I5 → R) :
    ∑ i : Idx, f (basis i.1) i.2 = ∑ b : Option I5, ∑ j : I5, f b j := by
  simp [Fintype.sum_prod_type,basis,Fintype.sum_option,Fin.sum_univ_succ]

private theorem mixed_moment (z w : Vec) :
    ∑ i, meas z i*meas w i = mass z*mass w + Complex.normSq (amp z w) := by
  unfold meas A
  rw [sum_idx (fun b j => Complex.normSq (amp (col b j) z)*Complex.normSq (amp (col b j) w))]
  exact frame_second w z

private theorem moment_diff (z w : Vec) (hz : mass z=1) (hw : mass w=1) :
    ∑ i, (meas w i-meas z i)^2 = 2*(1-Complex.normSq (amp z w)) := by
  have hZ := mixed_moment z z
  have hW := mixed_moment w w
  have hm := mixed_moment z w
  simp [hz,hw,self_amp] at hZ hW hm
  have hn (i : Idx) : (meas w i-meas z i)^2 = meas w i*meas w i + meas z i*meas z i - 2*(meas z i*meas w i) := by ring
  simp_rw [hn]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  linarith

private theorem natural_entropy (z : Vec) :
    ∑ i, -meas z i*Real.log (meas z i) = S (projector z)*Real.log 2 := by
  have hn : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  unfold S
  rw [← sum_idx (fun b j => eta (prob (projector z) b j)),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [prob_projector]
  unfold eta meas A
  field_simp

private theorem slope_sum : ∑ i : Idx, localSlope (meas centre i)*meas centre i =
    V5*Real.log 2-6 := by
  have hE : S (projector centre) = V5 := state_attains origin
  have h := natural_entropy centre
  rw [hE] at h
  have e (i : Idx) : localSlope (meas centre i)*meas centre i =
      -meas centre i*Real.log (meas centre i) - meas centre i := by
    by_cases hz : meas centre i=0 <;> simp [localSlope,hz] <;> ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib,h]
  have H : ∑ i, meas centre i = 6 := by
    unfold meas A
    rw [sum_idx (fun b j => Complex.normSq (amp (col b j) centre)), frame_first, centre_mass]
    ring
  rw [H]

private theorem shift_bound (w : Vec) (hw : amp centre w=0) (hm : mass w=1) :
    14/100 ≤ (∑ i : Idx, (localZero (meas centre i)*meas w i+
       localSlope (meas centre i)*(meas w i-meas centre i))) -
       3 - 4*(1+29/200)*(∑ i : Idx, max 0 (localWeight (meas centre i)-3/2)*(D i.1 i.2 w)^2)
       -2*(1/90)*(1+200/29)*(28635/10000) := by
  have eqp (i : Idx) : meas centre i = value (tag origin i.1 i.2) := by
    rw [←state_readout]
    exact (prob_projector _ _ _).symm
  have B := tangent_bound w hw
  rw [hm,mul_one] at B
  let C (i : Idx) := 4*(1+29/200)*(excessHigh (tag origin i.1 i.2):ℝ)*(D i.1 i.2 w)^2
  let g (i : Idx) := slopeLow (tag origin i.1 i.2)
  have hnum : (shift:ℝ) ≤ ∑ i : Idx, ((g i:ℝ)*meas w i-C i) := by
    simpa [C,g,meas,Fintype.sum_prod_type] using B
  let X (i : Idx) := max 0 (localWeight (meas centre i)-3/2)*(D i.1 i.2 w)^2
  have bound (i : Idx) : (g i:ℝ)*meas w i-C i ≤
      localZero (meas centre i)*meas w i + localSlope (meas centre i)*(meas w i-meas centre i) +
      localSlope (meas centre i)*meas centre i - 4*(1+29/200)*X i := by
    obtain ⟨hl,hh⟩ := actual_cap_weights (tag origin i.1 i.2)
    rw [← eqp] at hl hh
    have h1 := mul_le_mul_of_nonneg_right hl (Complex.normSq_nonneg (A i.1 i.2 w))
    have h2 := mul_le_mul_of_nonneg_right hh (sq_nonneg (D i.1 i.2 w))
    dsimp only [X,C,g,meas] at *
    linarith only [h1,h2]
  have hsum := hnum.trans (Finset.sum_le_sum (fun i _ => bound i))
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,slope_sum] at hsum
  have hV := PN4.Certificate.threshold_calibrated.2
  norm_num [PN4.Certificate.threshold,PN4.Certificate.T] at hV
  norm_num [shift] at hsum
  change _ ≤ _-3-4*(1+29/200)*(∑ i,X i)-_ 
  linarith only [hsum,hV]




/-- Closed cap for the reference centre, in the phase-aligned decomposition. -/
theorem closed_reference_cap (w : Vec) (hw : amp centre w=0) (hm : mass w=1) (t : ℝ)
    (ht : 0 ≤ t) (htT : t ≤ 1/90) :
    (14/100)*t ≤ (S (projector (fun x => (Real.sqrt (1-t):ℂ)*centre x+(Real.sqrt t:ℂ)*w x))-V5)*Real.log 2 := by
  let u := Real.sqrt (1-t)
  let v := Real.sqrt t
  let z := mix (u:ℂ) (v:ℂ) centre w
  let r := u*v
  have hu : u^2=1-t := Real.sq_sqrt (by linarith : 0 ≤ 1-t)
  have hv : v^2=t := Real.sq_sqrt ht
  have hr : r^2=t*(1-t) := by rw [show r^2 = u^2*v^2 by dsimp [r]; ring, hu,hv];ring
  have hw' : amp w centre=0 := by rw [←amp_flip,hw];simp
  have hz₀ : amp centre z = (u:ℂ) := by simp [z,right_mix,self_amp,centre_mass,hw]
  have hz₁ : amp w z = (v:ℂ) := by simp [z,right_mix,self_amp,hm,hw']
  have hzm : mass z = 1 := by
    have h := self_amp z
    change amp (mix _ _ _ _) z = _ at h
    rw [left_mix,hz₀,hz₁] at h
    have hh := congrArg Complex.re h
    simp only [Complex.star_def,Complex.conj_ofReal, ← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_re] at hh
    nlinarith only [hh,hu,hv]
  let p := meas centre
  let a := meas w
  let q := meas z
  let d := fun i : Idx => D i.1 i.2 w
  have aq (i : Idx) : q i-p i=2*r*d i+t*(a i-p i) := by
    dsimp only [q,p,d,a,r,meas,D,A,z]
    rw [right_mix]
    set c := amp (col (basis i.1) i.2) centre
    set b := amp (col (basis i.1) i.2) w
    simp only [Complex.normSq_apply, Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,
      Complex.im_ofReal_mul,Complex.mul_re, Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    linear_combination (c.re^2+c.im^2)*hu + (b.re^2+b.im^2)*hv
  have ptag (i : Idx) : p i = value (tag origin i.1 i.2) := by
    rw [←state_readout]
    exact (prob_projector _ _ _).symm
  have aone (i : Idx) : a i ∈ Set.Icc (0:ℝ) 1 := by
    exact ⟨Complex.normSq_nonneg _, by simpa [a,meas,A,col_mass,hm] using cauchy_mass (col (basis i.1) i.2) w⟩
  have ratio (i : Idx) (hi : p i ≠ 0) : capFloor (p i) ∈ Set.Ioo (0:ℝ) 1 ∧ capFloor (p i) ≤ q i/p i := by
    have htag : tag origin i.1 i.2 ≠ 0 := by intro h; apply hi;rw [ptag,h];rfl
    have ⟨hpR, _, hy1⟩ := cap_floor_interval htag
    rw [← ptag] at hpR hy1
    refine ⟨⟨sq_pos_of_pos hpR,hy1⟩,?_⟩
    let b := col (basis i.1) i.2
    have hbb := centre_bessel w b hw hm (col_mass ..)
    have hpn : ‖amp b centre‖^2=p i := Complex.sq_norm _
    have hb' : ‖amp b w‖ ≤ Real.sqrt (1-p i) := Real.le_sqrt_of_sq_le (by rw [Complex.sq_norm];exact hbb)
    have hl := cap_ratio (lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hi)) hpn hb' ht htT hpR.le
    dsimp only [q,meas,A,z]
    rw [right_mix, ← Complex.sq_norm]
    exact hl
  have H := cap_entropy_from_moments p a d q t r (28635/10000) ht htT hr
    (fun i => Complex.normSq_nonneg _) aone (by
      intro i hi
      have h : A i.1 i.2 centre=0 := Complex.normSq_eq_zero.mp hi
      simp [d,D,h]) aq ratio (by
        intro i
        have h := (actual_cap_weights (tag origin i.1 i.2)).2
        rw [←ptag] at h
        exact h.trans (by generalize tag origin i.1 i.2=k;fin_cases k <;> norm_num [excessHigh]))
    (by
      have hl := moment_diff centre z centre_mass hzm
      rw [hz₀, Complex.normSq_ofReal] at hl
      change ∑ i, (q i-p i)^2 = 2*(1-u*u) at hl
      rw [← sq,hu] at hl
      linarith only [hl])
    (by simpa [hw] using moment_diff centre w centre_mass hm)
    (by
      have hh := centre_stationary localSlope w hw
      simpa only [Fintype.sum_prod_type,p,meas,A,d,D,prob_projector] using hh)
  have B := mul_le_mul_of_nonneg_left (shift_bound w hw hm) ht
  have hnat : (∑ i,-q i*Real.log (q i)) = S (projector z)*Real.log 2 := natural_entropy z
  have hcent : (∑ i,-p i*Real.log (p i)) = V5*Real.log 2 := by
    rw [show V5 = S (projector centre) from (state_attains origin).symm]
    exact natural_entropy centre
  rw [hnat,hcent] at H
  change (14/100)*t ≤ (S (projector z)-V5)*Real.log 2
  dsimp only [p,a,d] at H
  linarith only [H,B]
#print axioms closed_reference_cap

end PN4.Local

