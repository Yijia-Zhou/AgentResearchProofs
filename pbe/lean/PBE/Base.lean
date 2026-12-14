module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
namespace PBE

def a : ℝ := 310907 / 10000000
def alpha : ℝ := 21370 / 100000
def b1 : ℝ := 75957 / 10000
def b2 : ℝ := 35876 / 10000
def b3 : ℝ := 16382 / 10000
def b4 : ℝ := 49294 / 100000
def beta : ℝ := 6672455060314922 / 100000000000000000
def gamma : ℝ := (1 - Real.log 2) / Real.pi ^ 2
def k : ℝ := (9 * Real.pi / 4) ^ (1 / 3 : ℝ)
def ve : ℝ := beta * Real.pi * k / (4 * gamma)
def C : ℝ := 4 * Real.pi * gamma / (3 * k)
def pc : ℝ := 2 * a / gamma

def weight (z : ℝ) := z / (1 + z)
def comp (z : ℝ) := 1 / (1 + z)
def d1 (r : ℝ) := 2 * a * b1 * Real.sqrt r
def d2 (r : ℝ) := 2 * a * b2 * r
def d3 (r : ℝ) := 2 * a * b3 * r * Real.sqrt r
def d4 (r : ℝ) := 2 * a * b4 * r ^ 2
def D (r : ℝ) := d1 r + d2 r + d3 r + d4 r
def mean (r : ℝ) := 1/2 + ((1/2) * d2 r + d3 r + (3/2) * d4 r) / D r
def variance (r : ℝ) :=
  ((1/4) * (d1 r*d2 r + d2 r*d3 r + d3 r*d4 r) +
    d1 r*d3 r + d2 r*d4 r + (9/4)*d1 r*d4 r) / (D r)^2
def L (r : ℝ) := Real.log (1 + 1 / D r)
def L1 (r : ℝ) := -mean r * comp (D r)
def L2 (r : ℝ) := comp (D r) * (weight (D r) * (mean r)^2 - variance r)
def P (r : ℝ) := pc * (1 + alpha*r) * L r
def P1 (r : ℝ) := pc * (alpha*r*L r + (1+alpha*r)*L1 r)
def P2 (r : ℝ) := pc * (alpha*r*(L r+2*L1 r) + (1+alpha*r)*L2 r)
def X (r : ℝ) := Real.exp (P r) - 1
def g1 (r : ℝ) := (1 + 1 / X r) * P1 r
def g2 (r : ℝ) := (1 + 1 / X r) * P2 r - (g1 r)^2 / (1 + X r)
def Y (r s : ℝ) := ve*s^2/(r*X r)
def Z (r s : ℝ) := (1+X r)*Y r s*(1+Y r s)
def T (r s : ℝ) := X r*comp (Z r s)
def F (r s : ℝ) := Real.log (1+T r s)

theorem gamma_pos : 0 < gamma := by
  have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
  unfold gamma
  exact div_pos (by linarith) (pow_pos Real.pi_pos _)

theorem k_pos : 0 < k := Real.rpow_pos_of_pos (by positivity) _
theorem ve_pos : 0 < ve := by
  unfold ve beta
  have := gamma_pos
  have := k_pos
  positivity

theorem D_pos {r : ℝ} (hr : 0 < r) : 0 < D r := by
  unfold D d1 d2 d3 d4 a b1 b2 b3 b4
  positivity

theorem P_pos {r : ℝ} (hr : 0 < r) : 0 < P r := by
  have hd := D_pos hr
  have hl : 0 < L r := Real.log_pos (lt_add_of_pos_right _ (one_div_pos.mpr hd))
  have := gamma_pos
  unfold P pc a alpha
  positivity

theorem X_pos {r : ℝ} (hr : 0 < r) : 0 < X r :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (P_pos hr))

theorem Y_nonneg {r : ℝ} (hr : 0 < r) (s : ℝ) : 0 ≤ Y r s := by
  have := X_pos hr
  have := ve_pos
  unfold Y
  positivity

theorem Z_nonneg {r : ℝ} (hr : 0 < r) (s : ℝ) : 0 ≤ Z r s := by
  have := X_pos hr
  have := Y_nonneg hr s
  unfold Z
  positivity

theorem T_pos {r : ℝ} (hr : 0 < r) (s : ℝ) : 0 < T r s := by
  have := X_pos hr
  have := Z_nonneg hr s
  unfold T comp
  positivity

end PBE
