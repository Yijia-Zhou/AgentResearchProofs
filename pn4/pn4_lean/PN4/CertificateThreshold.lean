import PN4.CertificateLog
import PN4.Statement

namespace PN4.Certificate

private def pLo : ℚ := 723606797749/1000000000000
private def pHi : ℚ := 723606797750/1000000000000
private def termLo (l u : ℚ) := l * logLower (1/u) 25
private def termHi (l u : ℚ) := u * logUpper (1/l) 25

private theorem term_interval {l u : ℚ} {p : ℝ}
    (hl : 0 < l) (hu : u ≤ 1) (hlu : l ≤ u)
    (hp : (l:ℝ) ≤ p) (hp' : p ≤ (u:ℝ)) :
    (termLo l u : ℝ) ≤ p * Real.log (1/p) ∧
    p * Real.log (1/p) ≤ (termHi l u : ℝ) := by
  have posl : (0:ℝ) < l := by exact_mod_cast hl
  have posp := lt_of_lt_of_le posl hp
  have posu := lt_of_lt_of_le posp hp'
  have hlo := (log_interval (r:=1/u) (by exact (one_le_div (hl.trans_le hlu)).2 hu) 25).1
  have hhi := (log_interval (r:=1/l) (by exact (one_le_div hl).2 (hlu.trans hu)) 25).2
  push_cast at hlo hhi
  have hlg₁ := Real.log_le_log (by positivity : 0 < 1/(u:ℝ)) (one_div_le_one_div_of_le posp hp')
  have hlg₂ := Real.log_le_log (by positivity : 0 < 1/p) (one_div_le_one_div_of_le posl hp)
  have poslog : 0 ≤ Real.log (1/p) := Real.log_nonneg ((one_le_div posp).2 (hp'.trans (by exact_mod_cast hu)))
  have hh := poslog.trans (hlg₂.trans hhi)
  constructor
  · change ((l * logLower (1/u) 25 : ℚ) : ℝ) ≤ _
    push_cast
    calc
      _ ≤ (l:ℝ)*Real.log (1/p) := mul_le_mul_of_nonneg_left (hlo.trans hlg₁) posl.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hp poslog
  · change _ ≤ ((u * logUpper (1/l) 25 : ℚ) : ℝ)
    push_cast
    calc
      _ ≤ p * (logUpper (1/l) 25 : ℝ) := mul_le_mul_of_nonneg_left (hlg₂.trans hhi) posp.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hp' hh

private def vLo : ℚ := 6*logLower 2 25 + 5*(termLo pLo pHi + termLo (1-pHi) (1-pLo))
private def vHi : ℚ := 6*logUpper 2 25 + 5*(termHi pLo pHi + termHi (1-pHi) (1-pLo))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem numerical :
    (threshold-1:ℚ)/T < vLo ∧ vHi < (threshold:ℚ)/T := by decide +kernel

/-- Exact one-tick calibration of the entropy threshold in the independent integer checker. -/
theorem threshold_calibrated :
    ((threshold : ℝ)-1)/T < PN4.V5 * Real.log 2 ∧
    PN4.V5 * Real.log 2 < (threshold:ℝ)/T := by
  let p := (5 + Real.sqrt 5) / 10
  have hlo : (pLo:ℝ) ≤ p := by
    norm_num [p,pLo]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hhi : p ≤ (pHi:ℝ) := by
    norm_num [p,pHi]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have h₁ := term_interval (l:=pLo) (u:=pHi) (by decide +kernel) (by decide +kernel) (by decide +kernel) hlo hhi
  have h₂ := term_interval (l:=1-pHi) (u:=1-pLo) (p:=1-p)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith)
  have hlog := log_interval (r:=2) (by decide +kernel) 25
  norm_num only [Rat.cast_ofNat] at hlog
  have hnon : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have hv : PN4.V5*Real.log 2 = 6*Real.log 2 + 5*(p*Real.log (1/p)+(1-p)*Real.log (1/(1-p))) := by
    unfold PN4.V5 PN4.h₂ PN4.eta
    dsimp [p]
    rw [one_div, Real.log_inv, one_div, Real.log_inv]
    field_simp
    <;> ring
  have hcalc₁ : ((threshold:ℝ)-1)/T < (vLo:ℝ) := by exact_mod_cast numerical.1
  have hcalc₂ : (vHi:ℝ) < (threshold:ℝ)/T := by exact_mod_cast numerical.2
  unfold vLo at hcalc₁
  unfold vHi at hcalc₂
  push_cast at hcalc₁ hcalc₂
  rw [hv]
  constructor <;> linarith only [hcalc₁,hcalc₂,hlog.1,hlog.2,h₁.1,h₁.2,h₂.1,h₂.2]

#print axioms threshold_calibrated
end PN4.Certificate
