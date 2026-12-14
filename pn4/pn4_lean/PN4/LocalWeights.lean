import PN4.LocalStationary
import PN4.CertificateThreshold

noncomputable section
namespace PN4.Local
open PN4.Equality PN4.Certificate

/-- Rational bounds for the four probability classes (zero, half, high, low). -/
def pLow : Fin 4 → ℚ := ![0,1/2,36180339/100000000,13819660/100000000]
def pHigh : Fin 4 → ℚ := ![0,1/2,36180340/100000000,13819661/100000000]
def floorLow : Fin 4 → ℚ := ![0,79035/100000,73005/100000,53465/100000]
private def rootLow : Fin 4 → ℚ := ![0,70710678/100000000,60150094/100000000,37174803/100000000]
private def complementHigh : Fin 4 → ℚ := ![0,70710679/100000000,79887209/100000000,92833367/100000000]
def slopeLow : Fin 4 → ℚ := ![44998/10000,-3069/10000,166/10000,9790/10000]
def excessHigh : Fin 4 → ℚ := ![0,0,265/10000,28635/10000]

private theorem p_interval (k : Fin 4) : (pLow k : ℝ) ≤ value k ∧ value k ≤ (pHigh k : ℝ) := by
  have lo : (223606797:ℝ)/100000000 ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  have hi : Real.sqrt 5 ≤ (223606798:ℝ)/100000000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  fin_cases k <;> norm_num [value, pLow,pHigh] <;> constructor <;> linarith

private def bMin (k : Fin 4) : ℚ := 99442892/100000000 -
    (10540926/100000000)*complementHigh k/rootLow k

set_option maxHeartbeats 0 in
private theorem numeric : ∀ k : Fin 4, k ≠ 0 →
    0 < pLow k ∧ pLow k ≤ pHigh k ∧ pHigh k < 1 ∧
    0 < rootLow k ∧ (rootLow k)^2 ≤ pLow k ∧
    0 ≤ complementHigh k ∧ 1-pLow k ≤ (complementHigh k)^2 ∧
    0 < bMin k ∧ 0 < floorLow k ∧ floorLow k ≤ (bMin k)^2 ∧ floorLow k < 1 ∧
    slopeLow k ≤ logLower (1/pHigh k) 40-1 ∧ 0 ≤ excessHigh k ∧
    (1-floorLow k - floorLow k*logLower (1/floorLow k) 12) ≤
      (3/2+excessHigh k)*pLow k*(1-floorLow k)^2 := by
  set_option maxRecDepth 100000 in decide +kernel

def capRoot (p : ℝ) := Real.sqrt (1-1/90) - Real.sqrt (1/90) * Real.sqrt (1-p) / Real.sqrt p

theorem cap_floor_interval {k : Fin 4} (hk : k ≠ 0) :
    0 < capRoot (value k) ∧ (floorLow k : ℝ) ≤ capFloor (value k) ∧ capFloor (value k) < 1 := by
  let p := value k
  have ⟨hpl, _, hph, hl,hl₂,hu,hu₂,hb,hy,hy₂,_,_,_,_⟩ := numeric k hk
  have ⟨hmin,hmax⟩ := p_interval k
  have hs : (rootLow k : ℝ) ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (le_trans (by exact_mod_cast hl₂) hmin)
  have hc : Real.sqrt (1-p) ≤ (complementHigh k : ℝ) := Real.sqrt_le_iff.mpr
    ⟨by exact_mod_cast hu, le_trans (by dsimp [p];linarith) (by exact_mod_cast hu₂ : (1:ℝ)-pLow k ≤ (complementHigh k : ℝ)^2)⟩
  have ht : Real.sqrt (1/90) ≤ (10540926:ℝ)/100000000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have ht' : (99442892:ℝ)/100000000 ≤ Real.sqrt (1-1/90) := Real.le_sqrt_of_sq_le (by norm_num)
  have hprod := mul_le_mul ht hc (Real.sqrt_nonneg _) (by norm_num)
  have hdiv := div_le_div₀ (by positivity : 0 ≤ (10540926:ℝ)/100000000 * (complementHigh k : ℝ))
    hprod (by exact_mod_cast hl : 0 < (rootLow k : ℝ)) hs
  have hlow : (bMin k : ℝ) ≤ capRoot p := by unfold bMin capRoot;push_cast;linarith only [ht',hdiv]
  have h0 := lt_of_lt_of_le (by exact_mod_cast hb : 0 < (bMin k : ℝ)) hlow
  refine ⟨h0, le_trans (by exact_mod_cast hy₂) (pow_le_pow_left₀ (by exact_mod_cast hb.le) hlow 2), ?_⟩
  have hlt : capRoot p < 1 := by
    have he : Real.sqrt (1-1/90) < 1 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    unfold capRoot
    exact lt_of_le_of_lt (sub_le_self _ (by positivity)) he
  change (capRoot p)^2 < 1
  nlinarith only [mul_pos (sub_pos.mpr hlt) (show 0 < 1+capRoot p by linarith)]

private theorem log_lower_rat {q : ℚ} (hq : 0 < q) (hq' : q ≤ 1) (j : ℕ) :
    (logLower (1/q) j : ℝ) ≤ -Real.log (q:ℝ) := by
  have h := (log_interval ((one_le_div hq).mpr hq') j).1
  simpa [one_div, Real.log_inv] using h

theorem actual_cap_weights (k : Fin 4) :
    (slopeLow k : ℝ) ≤ localZero (value k) + localSlope (value k) ∧
    max 0 (localWeight (value k) - 3/2) ≤ (excessHigh k : ℝ) := by
  by_cases hz : k = 0
  · subst k
    have h90 : Real.log (90:ℝ) = 6*Real.log 2 + Real.log (45/32) := by
      rw [show (90:ℝ) = 2^6*(45/32) by norm_num, Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
      norm_num
    have a := (log_interval (r:=2) (by decide) 10).1
    have b := (log_interval (r:=45/32) (by norm_num) 10).1
    have c : (44998:ℚ)/10000 ≤ 6*logLower 2 10 + logLower (45/32) 10 := by decide +kernel
    have c' := (Rat.cast_le (K:=ℝ)).2 c
    push_cast at a b c'
    norm_num [slopeLow,excessHigh,value,localZero,localSlope,localWeight,h90]
    linarith
  have ⟨hpl,hord,hph,_,_,_,_,_,hy,_,hy',hg,hh,hW⟩ := numeric k hz
  have ⟨hL,hU⟩ := p_interval k
  have hp := lt_of_lt_of_le (by exact_mod_cast hpl : (0:ℝ) < pLow k) hL
  have ⟨_,hf,hf'⟩ := cap_floor_interval hz
  have hy0 : 0 < (floorLow k : ℝ) := by exact_mod_cast hy
  have hy1 : (floorLow k : ℝ) < 1 := by exact_mod_cast hy'
  have hlf := log_lower_rat hy hy'.le 12
  have hlp := log_lower_rat (hpl.trans_le hord) hph.le 40
  have ht := entropyDefect_scaled hy0 hf
  have hden : 0 < value k*(1-capFloor (value k))^2 := mul_pos hp (sq_pos_of_pos (sub_pos.mpr hf'))
  simp only [localZero,localSlope,localWeight,if_neg hp.ne',zero_add]
  constructor
  · have hlog := Real.log_le_log hp hU
    have hcast : (slopeLow k : ℝ) ≤ (logLower (1/pHigh k) 40 : ℝ)-1 := by exact_mod_cast hg
    linarith
  · apply max_le (by exact_mod_cast hh)
    rw [sub_le_iff_le_add,capWeight,div_le_iff₀ hden]
    have hWC : 1-(floorLow k : ℝ) - (floorLow k : ℝ)*(logLower (1/floorLow k) 12 : ℝ) ≤
        (3/2+(excessHigh k : ℝ))*(pLow k : ℝ)*(1-(floorLow k : ℝ))^2 := by
      have H := (Rat.cast_le (K := ℝ)).2 hW
      push_cast at H
      exact H
    have hfirst : entropyDefect (floorLow k) ≤ (3/2+(excessHigh k : ℝ))*(value k)*(1-(floorLow k : ℝ))^2 := by
      unfold entropyDefect
      have ppos : 0 ≤ (3/2+(excessHigh k : ℝ))*(1-(floorLow k : ℝ))^2 :=
        mul_nonneg (by linarith [show (0:ℝ) ≤ excessHigh k by exact_mod_cast hh]) (sq_nonneg _)
      nlinarith only [hWC,mul_le_mul_of_nonneg_left hlf hy0.le,mul_le_mul_of_nonneg_left hL ppos]
    have hd := mul_le_mul_of_nonneg_left hfirst (sq_nonneg (capFloor (value k)-1))
    apply le_of_mul_le_mul_left (a := (1-(floorLow k : ℝ))^2) _ (sq_pos_of_pos (sub_pos.mpr hy1))
    linarith only [ht,hd]

#print axioms actual_cap_weights
end PN4.Local


