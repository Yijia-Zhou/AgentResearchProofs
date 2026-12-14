module

public import PBE.Base

@[expose] public section

noncomputable section
namespace PBE

def dSpec (r : ℝ) : ℝ :=
  let u := Real.sqrt r
  2*a*u*(b1+u*(b2+u*(b3+b4*u)))
def pSpec (r : ℝ) := -2*a*(1+alpha*r)*Real.log (1+(dSpec r)⁻¹)
def tSquared (r s : ℝ) := Real.pi*k*s^2/(4*r)
def vSpec (r s : ℝ) := beta*tSquared r s/gamma
def ySpec (r s : ℝ) := vSpec r s/(Real.exp (-pSpec r/gamma)-1)
def epsC (r s : ℝ) :=
  pSpec r + gamma*Real.log (1+vSpec r s*(1+ySpec r s)/(1+ySpec r s+(ySpec r s)^2))
def epsX (r : ℝ) := -(3*k)/(4*Real.pi*r)
def fcSpec (r s : ℝ) := epsC r s/epsX r
def qSpec (r s : ℝ) :=
  let f := fun x => fcSpec x s
  r * deriv (deriv f) r + 2 * deriv f r

theorem dSpec_eq {r : ℝ} (hr : 0 < r) : dSpec r = D r := by
  unfold dSpec D d1 d2 d3 d4
  generalize hu : Real.sqrt r = u
  have e : u ^ 2 = r := hu ▸ Real.sq_sqrt hr.le
  rw [← e]
  ring

theorem pSpec_eq {r : ℝ} (hr : 0 < r) : pSpec r = -(gamma * P r) := by
  simp only [pSpec, dSpec_eq hr, P, pc, L, one_div]
  field_simp [gamma_pos.ne']

theorem vSpec_eq (r s : ℝ) : vSpec r s = ve*s^2/r := by
  unfold vSpec ve tSquared
  ring

theorem ySpec_eq {r : ℝ} (hr : 0 < r) (s : ℝ) : ySpec r s = Y r s := by
  simp only [ySpec, pSpec_eq hr, neg_neg, mul_div_cancel_left₀ _ gamma_pos.ne',
    vSpec_eq, Y, X, div_div]

/-- The ratio between the two logarithm arguments, before taking logs. -/
private theorem stable_ratio (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    (1 + x) / (1 + x*y*(1+y)/(1+y+y^2)) =
      1 + x * comp ((1+x)*y*(1+y)) := by
  have h1 : 0 < 1+y+y^2 := by positivity
  have h2 : 0 < 1 + (1+x)*y*(1+y) := by positivity
  have h3 : 0 < 1 + x*y*(1+y)/(1+y+y^2) := by positivity
  unfold comp
  field_simp
  ring

theorem fcSpec_eq {r : ℝ} (hr : 0 < r) (s : ℝ) :
    fcSpec r s = C*r*F r s := by
  have hx := X_pos hr
  have hy := Y_nonneg hr s
  have hv : vSpec r s = X r * Y r s := by
    rw [vSpec_eq, Y]
    field_simp
  let A := 1 + X r*Y r s*(1+Y r s)/(1+Y r s+(Y r s)^2)
  have ha : 0 < A := by dsimp [A]; positivity
  have hX : 1 + X r = Real.exp (P r) := by unfold X; ring
  have hF : F r s = P r - Real.log A := by
    rw [F, T, Z, ← stable_ratio _ _ hx hy, Real.log_div (by positivity) ha.ne', hX,
      Real.log_exp]
  rw [fcSpec, epsC, pSpec_eq hr, ySpec_eq hr, hv, hF]
  change (-(gamma*P r) + gamma*Real.log A)/epsX r = _
  unfold epsX C
  have := k_pos
  have := Real.pi_pos
  field_simp
  ring

end PBE
