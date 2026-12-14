import PN4.EqualityDirection

namespace PN4.Certificate

private theorem log_one_add_le_sqrt (y : ℝ) (hy : 0 ≤ y) : Real.log (1+y) ≤ Real.sqrt y := by
  let t := Real.sqrt y
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have h := Real.sum_le_exp_of_nonneg ht 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  apply (Real.log_le_iff_le_exp (by positivity)).2
  have hs : t^2 = y := Real.sq_sqrt hy
  nlinarith [mul_nonneg ht (sq_nonneg (t-3/2))]

/-- Small normalized probabilities can have arbitrarily large log error. Their
    amplitude times the error has a uniform bound, also at r = 0. -/
theorem weighted_log_error {N r g w : ℝ} (hN : 0 < N) (hN' : N ≤ 9)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hg : r ≤ g)
    (hgap : g-r ≤ 28/(33554432*N) + 1/262144)
    (hw : 0 ≤ -Real.log g - w) (hw' : -Real.log g - w ≤ 2/1048576) :
    Real.sqrt (N*r) * |-Real.log r - w| ≤ 3/500 := by
  rcases hr.eq_or_lt with he|hr
  · norm_num [←he]
  have hg0 := hr.trans_le hg
  have hy : 0 ≤ (g-r)/r := by positivity
  have hl := log_one_add_le_sqrt ((g-r)/r) hy
  rw [show 1+(g-r)/r = g/r by field_simp;ring,Real.log_div hg0.ne' hr.ne'] at hl
  have hw0 : 0 ≤ -Real.log r-w := by linarith [Real.log_le_log hr hg]
  rw [abs_of_nonneg hw0]
  have hprod := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (N*r))
  rw [← Real.sqrt_mul (by positivity),show N*r*((g-r)/r)=N*(g-r) by field_simp] at hprod
  have hup : N*(g-r) ≤ 28/33554432 + 9/262144 := by
    calc
      _ ≤ N*(28/(33554432*N)+1/262144) := mul_le_mul_of_nonneg_left hgap hN.le
      _ = 28/33554432+N/262144 := by field_simp
      _ ≤ _ := by linarith
  have hb : Real.sqrt (N*(g-r)) ≤ 599/100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hup.trans (by norm_num)⟩
  have hsize : Real.sqrt (N*r) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [mul_le_mul_of_nonneg_left hr' hN.le]⟩
  have hloss := mul_le_mul hw' hsize (Real.sqrt_nonneg _) (by norm_num)
  nlinarith

/-- Summing the signed directional errors over a 30-column tight frame costs
    at most one sixth of the Euclidean norm of the chart displacement. -/
theorem sum_weight_error {ι : Type*} [Fintype ι] (hc : Fintype.card ι = 30)
    (e v : ι → ℝ) (U : ℝ) (hU : 0 ≤ U)
    (hn : ∑ i, (v i)^2 = 6*U) (hv : ∀ i, 0 ≤ v i)
    (he : ∀ i, |e i| ≤ (3/500)*v i) :
    |2 * ∑ i, e i| ≤ Real.sqrt U / 6 := by
  have htotal := (Finset.abs_sum_le_sum_abs e Finset.univ).trans
    (Finset.sum_le_sum (fun i _ => he i))
  rw [← Finset.mul_sum] at htotal
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ => (1:ℝ)) v
  simp [hc,hn] at hCS
  have hl : ∑ i, v i ≤ (27/2)* Real.sqrt U := by
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun i _ => hv i)) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hU]
    nlinarith
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith [Real.sqrt_nonneg U]

end PN4.Certificate


