import PN4.EqualityChecker

namespace PN4.Certificate

def sumEnergy (m : Fin 8 → Int) (w : Outcome → Weight) : Int :=
  ∑ i, (w i).value * (energyTick m i - 14)

def sumDir (m : Fin 8 → Int) (w : Outcome → Weight) (j : Fin 8) : Int :=
  ∑ i, (w i).value * dirTick m i j

def gradNumerator (m : Fin 8 → Int) (w : Outcome → Weight) (j : Fin 8) : Int :=
  16384 * sumDir m w j - 238453079 * m j * 1048576

def errNumerator (w : Outcome → Weight) : Int := 16384*(4 * ∑ i, (w i).value + 1048576)

def boxNumerator (m h : Fin 8 → Int) (w : Outcome → Weight) (rad : Int) : Int :=
  6 * (268435456 * sumEnergy m w - 238453079 * mticks m * 1048576 -
    2 * ∑ j, (|gradNumerator m w j| + errNumerator w) * h j -
    13 * 1048576 * 33554432 * ∑ j, h j ^ 2) - 1048576*33554432*16384*rad

private theorem center_formula (m : Fin 8 → Int) (w : Outcome → Weight) :
    lowerCenter m w =
      ((268435456 * sumEnergy m w - 238453079 * mticks m * 1048576 : Int):ℚ) /
      (1048576*33554432*268435456) := by
  unfold lowerCenter sumEnergy vUp qweight
  push_cast
  have h (i : Outcome) : ((w i).value : ℚ)/1048576*((energyTick m i : ℚ)-14)/33554432 =
      (((w i).value:ℚ)*((energyTick m i:ℚ)-14))/(1048576*33554432) := by ring
  simp_rw [h]
  rw [←Finset.sum_div]
  ring

private theorem grad_formula (m : Fin 8 → Int) (w : Outcome → Weight) (j : Fin 8) :
    approxGrad m w j = (gradNumerator m w j:ℚ)/(1048576*33554432*16384) := by
  unfold approxGrad gradNumerator sumDir vUp qweight
  push_cast
  have h (i : Outcome) : ((w i).value:ℚ)/1048576*(dirTick m i j:ℚ)/33554432 =
      ((w i).value:ℚ)*(dirTick m i j:ℚ)/(1048576*33554432) := by ring
  simp_rw [h]
  rw [←Finset.sum_div]
  ring

private theorem err_formula (w : Outcome → Weight) :
    gradError w = (errNumerator w:ℚ)/(1048576*33554432*16384) := by
  unfold gradError errNumerator qweight
  push_cast
  rw [←Finset.sum_div]
  ring

/-- A single positive integer comparison replaces all rational comparisons in
    the lower-box bound. The denominator is positive and independent of the data. -/
theorem boxNumerator_eq (m h : Fin 8 → Int) (w : Outcome → Weight) (rad : Int) :
    lowerBox m h w rad = (boxNumerator m h w rad:ℚ)/(6*1048576*33554432*268435456) := by
  unfold lowerBox boxNumerator
  rw [center_formula,err_formula]
  simp_rw [grad_formula,abs_div]
  push_cast
  rw [abs_of_pos (by norm_num : 0 < (1048576:ℚ)*33554432*16384)]
  have h₁ (j : Fin 8) : (|(gradNumerator m w j:ℚ)| / (1048576*33554432*16384) +
      (errNumerator w:ℚ)/(1048576*33554432*16384))*((h j:ℚ)/16384) =
      ((|(gradNumerator m w j:ℚ)|+(errNumerator w:ℚ))*(h j:ℚ))/(1048576*33554432*268435456) := by ring
  simp_rw [h₁,div_pow]
  simp only [←Finset.sum_div]
  ring

def strictIntegerCheck (b : Box) (ws : List Weight) : Bool :=
  decide (BoundsOK b ∧ WeightsOK b ws ∧ 0 ≤ boxRad b ∧
    ∑ j, (boxWidth b j)^2 ≤ (boxRad b)^2 ∧
    0 < boxNumerator (boxMid b) (boxWidth b) (readWeight ws) (boxRad b))

theorem strictIntegerCheck_eq (b : Box) (ws : List Weight) : strictIntegerCheck b ws = strictCheck b ws := by
  unfold strictIntegerCheck strictCheck
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  rw [boxNumerator_eq, div_pos_iff_of_pos_right (by norm_num)]
  simp

end PN4.Certificate


