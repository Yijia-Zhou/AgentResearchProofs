import PN4.EqualityAmplitude

namespace PN4.Certificate

private theorem coeff_norm (d : Fin 6) (n : I5) (v : Fin 9) : ‖trueCoeff d n v‖ ≤ 1 := by
  have hc (b : Option I5) (x : I5) : ‖col b n x‖ ≤ 1 := by
    cases b with
    | none => by_cases h : x=n <;> simp [col,h]
    | some a =>
      have hw : ‖omega‖ = 1 := by simp [omega,Complex.norm_exp]
      simp [col,norm_div,norm_pow,hw]
      apply inv_le_one_of_one_le₀; rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.one_le_sqrt.mpr (by norm_num)
  unfold trueCoeff
  split <;> simpa using hc (columnBasis d) (columnSlot v)

private theorem truncA (s : Int) : |(s:ℝ)/1073741824 - (s.tdiv A : ℝ)| ≤ 1 := by
  change |(s:ℝ)/1073741824 - (s.tdiv 1073741824 : ℝ)| ≤ 1
  have h := Int.mul_tdiv_add_tmod s 1073741824
  have hn : (s.tmod 1073741824).natAbs < 1073741824 := by rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by decide)
  have hp : -1073741824 ≤ s.tmod 1073741824 ∧ s.tmod 1073741824 ≤ 1073741824 := by omega
  have he : (1073741824:ℝ)*(s.tdiv 1073741824:ℝ) + (s.tmod 1073741824:ℝ) = s := by exact_mod_cast h
  exact abs_le.mpr ⟨by linarith [show (-1073741824:ℝ) ≤ (s.tmod 1073741824:ℝ) by exact_mod_cast hp.1],
    by linarith [show (s.tmod 1073741824:ℝ) ≤ 1073741824 by exact_mod_cast hp.2]⟩

private theorem rounded_norm {p : Int × Int} {c : ℂ} (hc : rounded c p) :
    ‖c - (⟨p.1,p.2⟩ : ℂ)/1073741824‖ ≤ 1/1073741824 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  have hs {r : ℝ} (h : |r| ≤ 51/100) : r^2 ≤ (51/100 : ℝ)^2 := sq_le_sq.mpr (by norm_num;exact h)
  norm_num [Complex.div_ofNat_re,Complex.div_ofNat_im]
  nlinarith [hs hc.1,hs hc.2]

/-- The signed-truncated directional product used by the gradient accumulator, in
    energy ticks. The pivot slot is included, though the checker needs only slots 1–8. -/
theorem direction_error (m : Fin 8 → Int) (hm : ∀ j, |(m j : ℝ)| ≤ 16384)
    (d : Fin 6) (n : I5) (v : Fin 9) :
    let a := amplitude (Samples.rows.getD (5*d.val+n.val) []) (List.ofFn m)
    let p := rowEntry d n v
    |33554432 * (star (chartAmp m d n) * trueCoeff d n v).re -
      ((p.1*a.1 + p.2*a.2).tdiv A : ℝ)| < 4 := by
  let a := amplitude (Samples.rows.getD (5*d.val+n.val) []) (List.ofFn m)
  let z : ℂ := ⟨a.1,a.2⟩
  let u : ℂ := 33554432*chartAmp m d n
  let c := trueCoeff d n v
  let p := rowEntry d n v
  let q : ℂ := (⟨p.1,p.2⟩ : ℂ)/1073741824
  have hd : ‖u-z‖ < 2 := amplitude_error m hm d n
  have hq : ‖c-q‖ ≤ 1/1073741824 := rounded_norm (sample_rows_calibrated d n v)
  have hc : ‖c‖ ≤ 1 := coeff_norm d n v
  have hu : ‖u‖ ≤ 33554432*3 := by
    simpa [u,norm_mul] using mul_le_mul_of_nonneg_left (chartAmp_bound m hm d n) (by norm_num : (0:ℝ) ≤ 33554432)
  have hz : ‖z‖ ≤ 33554432*3+2 := by linarith [(abs_lt.mp ((abs_norm_sub_norm_le u z).trans_lt hd)).1]
  have e₁ : ‖star (u-z)*c‖ ≤ 2 := by
    rw [norm_mul,norm_star]; simpa using mul_le_mul hd.le hc (norm_nonneg _) (by norm_num)
  have e₂ : ‖star z*(c-q)‖ ≤ (33554432*3+2)/1073741824 := by
    simpa [norm_mul,div_eq_mul_inv] using mul_le_mul hz hq (norm_nonneg _) (by norm_num)
  have hh : ‖star u*c - star z*q‖ ≤ 2+(33554432*3+2)/1073741824 := by
    rw [show star u*c - star z*q = star (u-z)*c + star z*(c-q) by rw [star_sub]; ring]
    exact (norm_add_le ..).trans (add_le_add e₁ e₂)
  have he := ((Complex.abs_re_le_norm _).trans hh)
  have ht := truncA (p.1*a.1+p.2*a.2)
  change |33554432 * (star (chartAmp m d n)*c).re - ((p.1*a.1+p.2*a.2).tdiv A : ℝ)| < 4
  have hur : (star u*c).re = 33554432*(star (chartAmp m d n)*c).re := by
    simp [u,Complex.mul_re,Complex.mul_im]; ring
  have hzr : (star z*q).re = ((p.1*a.1+p.2*a.2 : Int) : ℝ)/1073741824 := by
    simp [q,z,Complex.mul_re,Complex.div_ofNat_re,Complex.div_ofNat_im];ring
  rw [Complex.sub_re,hur,hzr] at he
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp he).1,(abs_le.mp ht).1],
    by linarith [(abs_le.mp he).2,(abs_le.mp ht).2]⟩

end PN4.Certificate

