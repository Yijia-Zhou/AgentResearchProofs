import PN4.Equality
import PN4.CertificateSamples

namespace PN4.Certificate

def ticks : I5 → Int × Int :=
  ![(480191942,0), (148387471,456689675), (-388483441,282249742),
    (-388483441,-282249742), (148387471,-456689675)]

noncomputable def unitPhase (r : I5) : ℂ := omega^r.val / (Real.sqrt 5 : ℂ)

private theorem unitAngle (r : I5) :
    unitPhase r = Complex.exp (↑((r.val : ℝ)*2*Real.pi/5) * Complex.I) / (Real.sqrt 5 : ℂ) := by
  unfold unitPhase omega
  rw [← Complex.exp_natCast_mul]
  push_cast
  ring_nf

private def ra (t : ℝ) (k : Int) : Prop := |1073741824*t - k| ≤ 51/100

private theorem sinRad {θ : ℝ} (hp : 0 ≤ Real.sin θ) :
    Real.sin θ / Real.sqrt 5 = Real.sqrt ((1 - (Real.cos θ)^2)/5) := by
  rw [← Real.sin_sq, Real.sqrt_div' _ (by norm_num), Real.sqrt_sq hp]

private theorem cos1 : Real.cos (2*Real.pi/5) = (Real.sqrt 5-1)/4 := by
  rw [show 2*Real.pi/5 = 2*(Real.pi/5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private theorem sin1 : Real.sin (2*Real.pi/5) / Real.sqrt 5 =
    Real.sqrt ((5+Real.sqrt 5)/40) := by
  rw [sinRad (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])),cos1]
  congr 1
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private theorem sin2 : Real.sin (Real.pi/5) / Real.sqrt 5 =
    Real.sqrt ((5-Real.sqrt 5)/40) := by
  rw [sinRad (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])),
    Real.cos_pi_div_five]
  congr 1
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private theorem ra_neg {t : ℝ} {k : Int} (h : ra t k) : ra (-t) (-k) := by
  simpa [ra,abs_le] using And.intro (by linarith [(abs_le.mp h).2] : -(51/100 : ℝ) ≤ 1073741824*(-t)-(-(k:ℝ)))
    (by linarith [(abs_le.mp h).1] : 1073741824*(-t)-(-(k:ℝ)) ≤ 51/100)

private theorem ra_sqrt (t : ℝ) (k : Int)
    (hk : 0 ≤ (k:ℝ)+51/100)
    (hlo : (((k:ℝ)-51/100)/1073741824)^2 ≤ t)
    (hhi : t ≤ (((k:ℝ)+51/100)/1073741824)^2) : ra (Real.sqrt t) k := by
  have lo := Real.le_sqrt_of_sq_le hlo
  have hi := (Real.sqrt_le_iff).2 ⟨(by positivity : 0 ≤ ((k:ℝ)+51/100)/1073741824),hhi⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem phase_rounded (r : I5) : ra (unitPhase r).re (ticks r).1 ∧ ra (unitPhase r).im (ticks r).2 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 5 ≠ 0 := by positivity
  have lo : (223606797749978 : ℝ)/100000000000000 ≤ Real.sqrt 5 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hi : Real.sqrt 5 ≤ (223606797749979 : ℝ)/100000000000000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have c0 : ra (1 / Real.sqrt 5) 480191942 := by
    rw [show 1 / Real.sqrt 5 = Real.sqrt 5 / 5 by field_simp; nlinarith]
    exact abs_le.mpr ⟨by norm_num; linarith,by norm_num; linarith⟩
  have c1 : ra (Real.cos (2*Real.pi/5) / Real.sqrt 5) 148387471 := by
    rw [cos1,show (Real.sqrt 5-1)/4 / Real.sqrt 5 = (5-Real.sqrt 5)/20 by field_simp; nlinarith]
    exact abs_le.mpr ⟨by norm_num; linarith,by norm_num; linarith⟩
  have c2 : ra (-Real.cos (Real.pi/5) / Real.sqrt 5) (-388483441) := by
    rw [Real.cos_pi_div_five,show -((1+Real.sqrt 5)/4)/Real.sqrt 5 = -(5+Real.sqrt 5)/20 by field_simp; nlinarith]
    exact abs_le.mpr ⟨by norm_num; linarith,by norm_num; linarith⟩
  have s1 : ra (Real.sin (2*Real.pi/5) / Real.sqrt 5) 456689675 := by
    rw [sin1]; apply ra_sqrt <;> norm_num <;> linarith
  have s2 : ra (Real.sin (Real.pi/5) / Real.sqrt 5) 282249742 := by
    rw [sin2]; apply ra_sqrt <;> norm_num <;> linarith
  rw [unitAngle]
  simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  fin_cases r
  · constructor
    · simpa [ra,ticks] using c0
    · norm_num [ra,ticks]
  · simpa [ticks] using And.intro c1 s1
  · change ra (Real.cos (2*2*Real.pi/5)/_) _ ∧ ra (Real.sin (2*2*Real.pi/5)/_) _
    rw [show 2*2*Real.pi/5 = Real.pi - Real.pi/5 by ring,Real.cos_pi_sub,Real.sin_pi_sub]
    exact ⟨c2,s2⟩
  · change ra (Real.cos (3*2*Real.pi/5)/_) _ ∧ ra (Real.sin (3*2*Real.pi/5)/_) _
    rw [show 3*2*Real.pi/5 = 2*Real.pi - (Real.pi - Real.pi/5) by ring,
      Real.cos_two_pi_sub,Real.sin_two_pi_sub,Real.cos_pi_sub,Real.sin_pi_sub,neg_div]
    exact ⟨by simpa [neg_div,ticks] using c2,by simpa [neg_div,ticks] using ra_neg s2⟩
  · change ra (Real.cos (4*2*Real.pi/5)/_) _ ∧ ra (Real.sin (4*2*Real.pi/5)/_) _
    rw [show 4*2*Real.pi/5 = 2*Real.pi - 2*Real.pi/5 by ring,Real.cos_two_pi_sub,Real.sin_two_pi_sub,
      neg_div]
    exact ⟨c1,ra_neg s1⟩

/-- The unit is A = 2³⁰ in both real components of the coefficient table. -/
def rounded (z : ℂ) (p : Int × Int) : Prop :=
  |1073741824*z.re - p.1| ≤ 51/100 ∧ |1073741824*z.im - p.2| ≤ 51/100

def columnTicks : Option I5 → I5 → I5 → Int × Int
  | none, n, x => if x = n then (1073741824,0) else (0,0)
  | some a, n, x => ticks ⟨(a.val*x.val^2+n.val*x.val)%5,Nat.mod_lt _ (by decide)⟩

theorem col_rounded (b : Option I5) (n x : I5) : rounded (col b n x) (columnTicks b n x) := by
  cases b with
  | none => by_cases h : x = n <;> norm_num [col,columnTicks,h,rounded]
  | some a => exact phase_rounded ⟨(a.val*x.val^2+n.val*x.val)%5,Nat.mod_lt _ (by decide)⟩

private theorem rounded_star {z : ℂ} {r i : Int} (h : rounded z (r,i)) :
    rounded (star z) (r,-i) := ⟨h.1,ra_neg h.2⟩

private theorem rounded_I {z : ℂ} {r i : Int} (h : rounded z (r,i)) :
    rounded (Complex.I*z) (-i,r) := by
  unfold rounded
  simp
  exact ⟨by simpa [ra] using ra_neg h.2,h.1⟩

def columnBasis (d : Fin 6) : Option I5 := Fin.cases none some d
def columnSlot : Fin 9 → I5 := ![0,1,1,2,2,3,3,4,4]
def isImagSlot : Fin 9 → Bool := ![false,false,true,false,true,false,true,false,true]

def intCoeff (d : Fin 6) (n : I5) (u : Fin 9) : Int × Int :=
  let q := columnTicks (columnBasis d) n (columnSlot u)
  if isImagSlot u then (q.2,q.1) else (q.1,-q.2)

noncomputable def trueCoeff (d : Fin 6) (n : I5) (u : Fin 9) : ℂ :=
  let z := star (col (columnBasis d) n (columnSlot u))
  if isImagSlot u then Complex.I*z else z

private theorem actual_rows : ∀ d n u,
    ((Samples.rows.getD (5*d.val+n.val) []).getD u.val (0,0)) = intCoeff d n u := by
  decide +kernel

/-- All 540 components used in every strict leaf refer to the actual fixed columns.
    Real coordinates are interleaved with imaginary coordinates, and the first column
    multiplies the real pivot. -/
theorem sample_rows_calibrated (d : Fin 6) (n : I5) (u : Fin 9) :
    rounded (trueCoeff d n u) (((Samples.rows.getD (5*d.val+n.val) []).getD u.val (0,0))) := by
  rw [actual_rows]
  unfold trueCoeff intCoeff
  have z := col_rounded (columnBasis d) n (columnSlot u)
  let q := columnTicks (columnBasis d) n (columnSlot u)
  have hstar := @rounded_star (col (columnBasis d) n (columnSlot u)) q.1 q.2 z
  split
  · simpa only [neg_neg] using @rounded_I _ q.1 (-q.2) hstar
  · exact rounded_star z

end PN4.Certificate



