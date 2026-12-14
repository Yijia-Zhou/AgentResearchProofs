import PN4.EqualityCoefficients
import PN4.Frame
import PN4.CertificateGeometry

namespace PN4.Certificate

def inTicks (m : Fin 8 → Int) : Fin 9 → Int := Fin.cases J m
def rowEntry (d : Fin 6) (n : I5) (u : Fin 9) :=
  ((Samples.rows.getD (5*d.val+n.val) []).getD u.val (0,0))

def dotTicks (m : Fin 8 → Int) (f : Fin 9 → Int) : Int := ∑ u, inTicks m u * f u

private theorem rows_eq : ∀ d n,
    Samples.rows.getD (5*d.val+n.val) [] = List.ofFn (rowEntry d n) := by decide +kernel

theorem amplitude_formula (m : Fin 8 → Int) (d : Fin 6) (n : I5) :
    amplitude (Samples.rows.getD (5*d.val+n.val) []) (List.ofFn m) =
    ((dotTicks m (fun u => (rowEntry d n u).1)).tdiv 524288,
     (dotTicks m (fun u => (rowEntry d n u).2)).tdiv 524288) := by
  rw [rows_eq]
  simp [amplitude, dotTicks, Fin.sum_univ_succ,List.ofFn_succ,inTicks,add_assoc]

private theorem truncation (a : Int) : |(a : ℝ) / 524288 - ↑(a.tdiv 524288)| ≤ 1 := by
  have hh := Int.mul_tdiv_add_tmod a 524288
  have hn : (a.tmod 524288).natAbs < 524288 := by
    rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by decide)
  have hb : -524288 ≤ a.tmod 524288 ∧ a.tmod 524288 ≤ 524288 := by omega
  have he : (524288 : ℝ) * (a.tdiv 524288 : ℝ) + (a.tmod 524288 : ℝ) = a := by exact_mod_cast hh
  exact abs_le.mpr ⟨by linarith [show (-524288:ℝ) ≤ (a.tmod 524288:ℝ) by exact_mod_cast hb.1],
    by linarith [show (a.tmod 524288:ℝ) ≤ 524288 by exact_mod_cast hb.2]⟩

private theorem dot_error (m : Fin 8 → Int) (hm : ∀ i, |(m i : ℝ)| ≤ 16384)
    (f : Fin 9 → Int) (g : Fin 9 → ℝ)
    (h : ∀ u, |1073741824*g u - f u| ≤ 51/100) :
    |2048 * (∑ u, (inTicks m u : ℝ)*g u) - ↑((dotTicks m f).tdiv 524288)| ≤ 7/6 := by
  have hw (u : Fin 9) : |(inTicks m u : ℝ)| ≤ 16384 := by
    refine Fin.cases ?_ (fun j => ?_) u
    · norm_num [inTicks,J]
    · exact hm j
  have herr (u : Fin 9) : |(inTicks m u : ℝ) * (1073741824*g u - f u)| ≤ 16384 * (51/100) := by
    rw [abs_mul]
    exact mul_le_mul (hw u) (h u) (abs_nonneg _) (by norm_num)
  have hs := (Finset.abs_sum_le_sum_abs (fun u => (inTicks m u : ℝ)*(1073741824*g u-f u))
      Finset.univ).trans (Finset.sum_le_sum (fun u _ => herr u))
  have hid : ∑ u, (inTicks m u : ℝ)*(1073741824*g u-f u) =
      1073741824 * (∑ u, (inTicks m u : ℝ)*g u) - (dotTicks m f : ℝ) := by
    simp only [dotTicks,Int.cast_sum,Int.cast_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro u _; ring
  rw [hid] at hs
  norm_num at hs
  have ht := abs_le.mp (truncation (dotTicks m f))
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hs).1, ht.1],by linarith [(abs_le.mp hs).2, ht.2]⟩

noncomputable def chartAmp (m : Fin 8 → Int) (d : Fin 6) (n : I5) : ℂ :=
  (∑ j, star (col (columnBasis d) n j) * chart (fun i => (m i : ℝ)) j) / 16384

private theorem chartAmp_formula (m : Fin 8 → Int) (d : Fin 6) (n : I5) :
    chartAmp m d n = (∑ u, (inTicks m u : ℂ) * trueCoeff d n u) / 16384 := by
  unfold chartAmp
  congr 1
  simp [inTicks,J,trueCoeff,columnSlot,isImagSlot,Fin.sum_univ_succ,chart]
  push_cast
  rw [show ∀ (x y : ℝ), (⟨x,y⟩ : ℂ) = ↑x + ↑y * Complex.I by
    intro x y; apply Complex.ext <;> simp]
  repeat rw [show ∀ (x y : ℝ), (⟨x,y⟩ : ℂ) = ↑x + ↑y * Complex.I by
    intro x y; apply Complex.ext <;> simp]
  push_cast
  ring

/-- In units of T=2²⁵ the actual, signed-truncated center amplitude has
    Euclidean error strictly below two ticks. -/
theorem amplitude_error (m : Fin 8 → Int) (hm : ∀ i, |(m i : ℝ)| ≤ 16384) (d : Fin 6) (n : I5) :
    let a := amplitude (Samples.rows.getD (5*d.val+n.val) []) (List.ofFn m)
    ‖(33554432:ℂ) * chartAmp m d n - (⟨(a.1 : ℝ),(a.2 : ℝ)⟩ : ℂ)‖ < 2 := by
  dsimp only
  rw [amplitude_formula,chartAmp_formula]
  let f := trueCoeff d n
  let q := rowEntry d n
  have hr := dot_error m hm (fun u => (q u).1) (fun u => (f u).re)
    (fun u => (sample_rows_calibrated d n u).1)
  have hi := dot_error m hm (fun u => (q u).2) (fun u => (f u).im)
    (fun u => (sample_rows_calibrated d n u).2)
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  change _ < (2:ℝ)^2
  norm_num [Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
    Complex.re_sum,Complex.im_sum]
  dsimp [f,q] at hr hi
  have sl {x : ℝ} (hx : |x| ≤ 7/6) : x^2 ≤ (7/6 : ℝ)^2 :=
    sq_le_sq.mpr (by norm_num; exact hx)
  nlinarith [sl hr,sl hi]

private theorem col_mass_one (b : Option I5) (j : I5) : PN4.mass (col b j) = 1 := by
  cases b with
  | none => simp [PN4.mass,col,apply_ite]
  | some a =>
    have hw : Complex.normSq omega = 1 := by
      rw [← Complex.sq_norm]; simp [omega,Complex.norm_exp]
    simp [PN4.mass,col,map_pow,map_div₀,hw,Complex.normSq_ofReal, ← _root_.sq, Real.sq_sqrt]

theorem chartAmp_bound (m : Fin 8 → Int) (hm : ∀ i, |(m i : ℝ)| ≤ 16384) (d : Fin 6) (n : I5) :
    ‖chartAmp m d n‖ ≤ 3 := by
  have hc := cauchy_mass (col (columnBasis d) n) (chart (fun i => (m i : ℝ)))
  rw [col_mass_one,one_mul,← Complex.sq_norm] at hc
  have ht : PN4.mass (chart fun i => (m i : ℝ)) = mass (fun i => (m i : ℝ)) := rfl
  rw [ht,mass_eq] at hc
  have h (j : Fin 8) : (m j : ℝ)^2 ≤ 16384^2 := sq_le_sq.mpr (by norm_num; exact hm j)
  unfold chartAmp
  rw [norm_div,Complex.norm_ofNat]
  change ‖amp _ _‖ / 16384 ≤ 3
  apply (div_le_iff₀ (by norm_num)).2
  nlinarith [h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7]

private theorem floor_error (s : Int) :
    |((s/33554432 : Int) : ℝ) - (s : ℝ) / 33554432| ≤ 1 := by
  have hh : s % 33554432 + 33554432 * (s / 33554432) = s := by omega
  have he : ((s % 33554432 : Int) : ℝ) + 33554432 * ((s/33554432 : Int) : ℝ) = s := by
    exact_mod_cast hh
  have hp : 0 ≤ ((s%33554432 : Int) : ℝ) := by exact_mod_cast Int.emod_nonneg s (by decide : (33554432:Int) ≠ 0)
  have hq : ((s%33554432 : Int) : ℝ) < 33554432 := by exact_mod_cast Int.emod_lt_of_pos s (by decide : (0:Int) < 33554432)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The integer energy in the independent strict-leaf checker differs from
    T times the exact squared overlap by less than 14 ticks. -/
theorem energy_error (m : Fin 8 → Int) (hm : ∀ i, |(m i : ℝ)| ≤ 16384) (d : Fin 6) (n : I5) :
    let a := amplitude (Samples.rows.getD (5*d.val+n.val) []) (List.ofFn m)
    |(((sq a.1+sq a.2)/T : Int) : ℝ) - 33554432*Complex.normSq (chartAmp m d n)| < 14 := by
  let a := amplitude (Samples.rows.getD (5*d.val+n.val) []) (List.ofFn m)
  let z : ℂ := ⟨a.1,a.2⟩
  let u : ℂ := 33554432*chartAmp m d n
  have hdiff : ‖u-z‖ < 2 := amplitude_error m hm d n
  have hu : ‖u‖ ≤ 33554432*3 := by
    simpa [u,norm_mul] using mul_le_mul_of_nonneg_left (chartAmp_bound m hm d n) (by norm_num : (0:ℝ) ≤ 33554432)
  have h := (abs_norm_sub_norm_le u z).trans_lt hdiff
  have hz : ‖u‖+‖z‖ ≤ 33554432*6+2 := by linarith [(abs_lt.mp h).1]
  have hp : |(‖u‖-‖z‖)*(‖u‖+‖z‖)| ≤ 2*(33554432*6+2) := by
    rw [abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul h.le hz (by positivity) (by norm_num)
  have hzz : ‖z‖^2 = ((sq a.1+sq a.2 : Int) : ℝ) := by
    simp [Complex.sq_norm, Complex.normSq_apply,z,sq]
  have huu : ‖u‖^2 = 33554432^2*Complex.normSq (chartAmp m d n) := by
    simp [u,norm_mul,mul_pow, Complex.normSq_eq_norm_sq]
  rw [show (‖u‖-‖z‖)*(‖u‖+‖z‖) = ‖u‖^2-‖z‖^2 by ring,huu,hzz] at hp
  have hf := abs_le.mp (floor_error (sq a.1+sq a.2))
  change |(((sq a.1+sq a.2)/33554432 : Int):ℝ) - 33554432*Complex.normSq (chartAmp m d n)| < 14
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp hp).2,hf.1],by linarith [(abs_le.mp hp).1,hf.2]⟩

end PN4.Certificate


