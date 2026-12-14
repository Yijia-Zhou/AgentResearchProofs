import PN4.EqualityWeight
import PN4.CertificateLog

namespace PN4.Certificate

theorem up_bounds (x n : Int) (hn : 0 < n) :
    x ≤ n * up x n ∧ n*up x n < x+n := by
  unfold up
  have h := Int.emod_add_mul_ediv (x+n-1) n
  have hpos := Int.emod_nonneg (x+n-1) hn.ne'
  have hlt := Int.emod_lt_of_pos (x+n-1) hn
  omega

/-- The clamped, upward-rounded grid index used by the checker. Here n is the
    exact squared norm in units of J², and s is the truncated overlap in units of T. -/
def grid (s n : Int) := min K (max 1 (up ((s+14)*8*K) n))

theorem grid_bounds (s n : Int) (N r : ℝ) (hN : 0 < N) (hn : (n:ℝ) = 268435456*N)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (he : |(s:ℝ) - 33554432*(N*r)| ≤ 14) :
    r ≤ (grid s n : ℝ)/262144 ∧
    (grid s n : ℝ)/262144-r ≤ 28/(33554432*N)+1/262144 := by
  have hnpos : 0 < n := by
    have : (0:ℝ) < n := by rw [hn]; positivity
    exact_mod_cast this
  let t := up ((s+14)*8*K) n
  have bnd := up_bounds ((s+14)*8*K) n hnpos
  have h₁ : ((s:ℝ)+14)*8*262144 ≤ (n:ℝ)*(t:ℝ) := by exact_mod_cast bnd.1
  have h₂ : (n:ℝ)*(t:ℝ) ≤ ((s:ℝ)+14)*8*262144+n := by exact_mod_cast bnd.2.le
  rw [hn] at h₁ h₂
  have h₃ : r ≤ (t:ℝ)/262144 := by
    apply le_of_mul_le_mul_left (a := N) _ hN
    nlinarith [(abs_le.mp he).1]
  have h₄ : (t:ℝ)/262144 ≤ r+28/(33554432*N)+1/262144 := by
    apply le_of_mul_le_mul_left (a := N) _ hN
    rw [mul_add,mul_add,show N*(28/(33554432*N)) = 28/33554432 by field_simp]
    nlinarith [(abs_le.mp he).2]
  change r ≤ ((min (262144 : Int) (max 1 t) : Int) : ℝ)/262144 ∧ _
  unfold grid K
  push_cast
  change r ≤ min _ (max _ (t:ℝ)) / 262144 ∧ min _ (max _ (t:ℝ)) / 262144 -r ≤ _
  constructor
  · rw [le_div_iff₀ (by norm_num), le_min_iff]
    exact ⟨by linarith, le_trans (by linarith : r*262144 ≤ (t:ℝ)) (le_max_right ..)⟩
  · have hm : max 1 (t:ℝ)/262144 ≤ r+28/(33554432*N)+1/262144 := by
      by_cases h : (1:ℝ) ≤ t
      · rwa [max_eq_right h]
      · rw [max_eq_left (le_of_not_ge h)]; linarith [show 0 ≤ 28/(33554432*N) by positivity]
    have := div_le_div_of_nonneg_right (min_le_right 262144 (max 1 (t:ℝ))) (by norm_num : (0:ℝ) ≤ 262144)
    linarith

theorem calibrated_grid_error (s n : Int) (N r : ℝ) (hN : 0 < N) (hmax : N ≤ 9)
    (hn : (n:ℝ) = 268435456*N) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : |(s:ℝ)-33554432*(N*r)| ≤ 14)
    (w : Weight) (hw : w.index = grid s n) (hl : logCalibrated w = true) :
    Real.sqrt (N*r)*|-Real.log r-(w.value:ℝ)/B| ≤ 3/500 := by
  have G := grid_bounds s n N r hN hn hr hr' he
  have L := logCalibrated_sound hl
  rw [hw] at L
  norm_num [K,B] at L ⊢
  exact weighted_log_error hN hmax hr hr' G.1 G.2 (by linarith [L.1]) (by linarith [L.2])

end PN4.Certificate


