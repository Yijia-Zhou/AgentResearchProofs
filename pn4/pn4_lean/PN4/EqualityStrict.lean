import PN4.EqualityBox

namespace PN4.Certificate

def qweight (w : Outcome → Weight) (i : Outcome) : ℚ := ((w i).value : ℚ)/1048576
def vUp : ℚ := 238453079/33554432

def lowerCenter (m : Fin 8 → Int) (w : Outcome → Weight) : ℚ :=
  (∑ i, qweight w i * ((energyTick m i : ℚ)-14)/33554432) -
    vUp*((mticks m : ℚ)/268435456)

def approxGrad (m : Fin 8 → Int) (w : Outcome → Weight) (j : Fin 8) : ℚ :=
  (∑ i, qweight w i * (dirTick m i j : ℚ)/33554432) - vUp*((m j : ℚ)/16384)

def gradError (w : Outcome → Weight) : ℚ := (4*∑ i, qweight w i + 1)/33554432

def lowerBox (m h : Fin 8 → Int) (w : Outcome → Weight) (rad : Int) : ℚ :=
  lowerCenter m w - 2*∑ j, (|approxGrad m w j|+gradError w)*((h j:ℚ)/16384)
    - 13 * ∑ j, ((h j:ℚ)/16384)^2 - (rad:ℚ)/(16384*6)

@[simp] theorem cast_qweight (w : Outcome → Weight) (i) : (qweight w i : ℝ) = weightR w i := by
  simp [weightR,qweight]

private theorem center_le (m : Fin 8 → Int) (hm : ∀ j, |(m j:ℝ)| ≤ 16384)
    (w : Outcome → Weight) (hw : ∀ i, GoodWeight m w i) :
    (lowerCenter m w : ℝ) ≤ (∑ i, weightR w i * Complex.normSq (amplitudes (centerZ m) i)) -
      (V5*Real.log 2)*PN4.mass (centerZ m) := by
  have hc (i) : weightR w i * ((energyTick m i:ℝ)-14)/33554432 ≤ weightR w i *
      Complex.normSq (amplitudes (centerZ m) i) := by
    rw [center_amp]
    have e := (abs_lt.mp (energy_error m hm (idBasis i.1) i.2)).2
    change (energyTick m i:ℝ) - _ < 14 at e
    have hpos : 0 ≤ weightR w i := div_nonneg (by exact_mod_cast (hw i).2.1) (by norm_num)
    nlinarith only [mul_nonneg hpos (le_of_lt (sub_pos.mpr e))]
  have ht := mul_le_mul_of_nonneg_right threshold_calibrated.2.le (center_mass_bounds m hm).1.le
  have ht' : (V5*Real.log 2)*PN4.mass (centerZ m) ≤ (vUp:ℝ) * ((mticks m:ℝ)/268435456) := by
    rw [←center_norm]; norm_num [vUp,threshold,T] at ht ⊢; exact ht
  unfold lowerCenter
  push_cast
  simpa using sub_le_sub (Finset.sum_le_sum (fun i _ => hc i)) ht'

noncomputable def actualGrad (m : Fin 8 → Int) (w : Outcome → Weight) (j : Fin 8) : ℝ :=
  (∑ i, weightR w i * (star (amplitudes (centerZ m) i) * trueCoeff (idBasis i.1) i.2 j.succ).re) -
    (V5*Real.log 2)*((m j:ℝ)/16384)

private theorem grad_le (m : Fin 8 → Int) (hm : ∀ j, |(m j:ℝ)| ≤ 16384)
    (w : Outcome → Weight) (hw : ∀ i, GoodWeight m w i) (j : Fin 8) :
    |actualGrad m w j| ≤ (|approxGrad m w j|+gradError w : ℚ) := by
  let f := fun (i : Outcome) => (star (amplitudes (centerZ m) i)*trueCoeff (idBasis i.1) i.2 j.succ).re
  have he (i) : |weightR w i * f i - weightR w i * (dirTick m i j:ℝ)/33554432| ≤
      4*weightR w i/33554432 := by
    have h := direction_error m hm (idBasis i.1) i.2 j.succ
    change |33554432 * _ - (dirTick m i j:ℝ)| < 4 at h
    have hpos : 0 ≤ weightR w i := div_nonneg (by exact_mod_cast (hw i).2.1) (by norm_num)
    have h' : |33554432 * f i - (dirTick m i j:ℝ)| ≤ 4 := by simpa [f,center_amp] using h.le
    rw [show weightR w i*f i - weightR w i*(dirTick m i j:ℝ)/33554432 =
        (weightR w i/33554432)*(33554432*f i-(dirTick m i j:ℝ)) by ring,abs_mul,abs_of_nonneg (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h' hpos]
  have hsum := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum (fun i _ => he i))
  rw [Finset.sum_sub_distrib] at hsum
  have hth : |V5*Real.log 2-(vUp:ℝ)| ≤ 1/33554432 := by
    have ht := threshold_calibrated
    norm_num [threshold,T] at ht; norm_num [vUp,abs_le]; constructor <;> linarith
  have ht' := mul_le_mul hth (hm j) (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at ht'
  have hdiff : |actualGrad m w j - (approxGrad m w j:ℝ)| ≤ (gradError w:ℝ) := by
    unfold actualGrad approxGrad gradError
    push_cast
    simp only [cast_qweight]
    change |((∑ i, weightR w i * f i)-_) - ((∑ i, weightR w i*(dirTick m i j:ℝ)/33554432)-_)| ≤ _
    rw [show ∀ a b c d : ℝ, (a-b)-(c-d) = (a-c)-(b-d) by intros;ring]
    have hth' : |V5*Real.log 2*((m j:ℝ)/16384)-(vUp:ℝ)*((m j:ℝ)/16384)| ≤ 1/33554432 := by
      rw [show V5*Real.log 2*((m j:ℝ)/16384)-(vUp:ℝ)*((m j:ℝ)/16384) =
          ((V5*Real.log 2-(vUp:ℝ))*(m j:ℝ))/16384 by ring,abs_div];rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 16384)];linarith
    have hboth := (abs_sub ..).trans (add_le_add hsum hth')
    simp only [←Finset.sum_div,←Finset.mul_sum] at hboth ⊢
    linarith
  push_cast
  linarith only [(abs_add_le (actualGrad m w j - (approxGrad m w j:ℝ)) (approxGrad m w j:ℝ)),hdiff,
    show |(actualGrad m w j - (approxGrad m w j:ℝ)) + (approxGrad m w j:ℝ)| = |actualGrad m w j| by ring_nf]

theorem lowerBox_sound (m h : Fin 8 → Int) (w : Outcome → Weight) (rad : Int)
    (hm : ∀ j, |(m j:ℝ)| ≤ 16384) (hw : ∀ i, GoodWeight m w i)
    (hr : 0 ≤ rad) (hrsq : ∑ j, (h j)^2 ≤ rad^2)
    (v : Fin 8 → ℝ) (hv : ∀ j, |v j| ≤ (h j:ℝ)/16384) :
    (lowerBox m h w rad:ℝ) ≤ gap (line (centerZ m) (displacement v) 1) := by
  have hz : centerZ m 0 = 1 := by norm_num [centerZ,chart]
  have hu : displacement v 0 = 0 := rfl
  have H := chart_approx_taylor _ _ hz hu (weightR w)
    (fun i => (physical_weights m hm w hw i).1) (fun i => (physical_weights m hm w hw i).2)
  have hlin : (∑ i, weightR w i * (star (amplitudes (centerZ m) i)*amplitudes (displacement v) i).re) -
      (V5*Real.log 2)*crossTerm (centerZ m) (displacement v) = ∑ j, actualGrad m w j*v j := by
    simp_rw [cross_expansion, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [center_cross,actualGrad,Finset.mul_sum,sub_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    congr 1
    · apply Finset.sum_congr rfl; intro i _;ring
    · ring
  rw [hlin,delta_norm] at H
  have hb (j) : 0 ≤ (|approxGrad m w j|+gradError w : ℚ) := by
    exact_mod_cast (abs_nonneg _).trans (grad_le m hm w hw j)
  have hl (j) : -(↑(|approxGrad m w j|+gradError w:ℚ)*((h j:ℝ)/16384)) ≤ actualGrad m w j*v j := by
    have hi := mul_le_mul (grad_le m hm w hw j) (hv j) (abs_nonneg _) (by exact_mod_cast hb j)
    rw [←abs_mul] at hi;exact (abs_le.mp hi).1
  have hlinlow := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hl j)
  rw [Finset.sum_neg_distrib] at hlinlow
  have hpow (j) : (v j)^2 ≤ ((h j:ℝ)/16384)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg ((abs_nonneg _).trans (hv j))]
    exact hv j
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpow j)
  have hsr : Real.sqrt (∑ j, (v j)^2) ≤ (rad:ℝ)/16384 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact div_nonneg (by exact_mod_cast hr) (by norm_num)
    · apply hs.trans
      simp only [div_pow,←Finset.sum_div]
      gcongr
      exact_mod_cast hrsq
  have hc := center_le m hm w hw
  unfold lowerBox
  push_cast at *
  linarith only [H,hc,hs,hsr,hlinlow]

end PN4.Certificate



