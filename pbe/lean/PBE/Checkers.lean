module

public import PBE.Terms

@[expose] public section

noncomputable section
namespace PBE

/-! In Formula::evaluate the PW expressions through X and the point-real
    expressions y, R, Z are exactly the formulas in Base (Y, Z, T). -/
namespace Cpp
def wExp (r : ℝ) := -(Real.exp (-P r) - 1)
def lx (r : ℝ) := P1 r / wExp r
def jx (r : ℝ) := P2 r / wExp r - comp (X r) * (lx r)^2
def ly (r : ℝ) := -1 - lx r
def jy (r : ℝ) := -jx r
def lr (r s : ℝ) := P1 r + (1 + weight (Y r s)) * ly r
def jr (r s : ℝ) := P2 r + (1 + weight (Y r s)) * jy r +
  weight (Y r s) * comp (Y r s) * (ly r)^2
def lz (r s : ℝ) := lx r - weight (Z r s) * lr r s
def jz (r s : ℝ) := jx r - weight (Z r s) * jr r s -
  weight (Z r s) * comp (Z r s) * (lr r s)^2
end Cpp

/-- Formula::evaluate, with the final un-factored term 2 log(1+Z). -/
def qCppReal (r s : ℝ) :=
  let z := T r s
  let H := Real.log (1 + z)
  C * (2 * H + weight z * (3 * Cpp.lz r s + Cpp.jz r s + comp z * (Cpp.lz r s)^2))

theorem qCppReal_eq_stable {r : ℝ} (hr : 0 < r) (s : ℝ) :
    qCppReal r s = qStable r s := by
  have hx := X_pos hr
  have hex : Real.exp (P r) = 1 + X r := by unfold X; ring
  have hw : Cpp.wExp r = X r / (1 + X r) := by
    rw [Cpp.wExp, Real.exp_neg, hex]
    field_simp [show 1 + X r ≠ 0 by positivity]
    ring
  have hratio (p : ℝ) : p / Cpp.wExp r = (1 + 1 / X r) * p := by
    rw [hw]
    field_simp [hx.ne', show 1 + X r ≠ 0 by positivity]
    ring
  have hl : Cpp.lx r = g1 r := hratio _
  have hj : Cpp.jx r = g2 r := by rw [Cpp.jx, hl, hratio, g2, comp]; ring
  have hly : Cpp.ly r = j r := by rw [Cpp.ly, hl, j]
  have h_lr : Cpp.lr r s = b r s := by rw [Cpp.lr, hly, b, m]; ring
  have h_jr : Cpp.jr r s = bDot r s := by rw [Cpp.jr, Cpp.jy, hj, hly, bDot, m]; ring
  have h_lz : Cpp.lz r s = t1 r s := by rw [Cpp.lz, hl, h_lr, t1, w]
  have h_jz : Cpp.jz r s = t2 r s := by rw [Cpp.jz, hj, h_jr, h_lr, t2, w]; ring
  simp only [qCppReal, h_lz, h_jz, qStable, F, F1, F2, W]
  ring

/-! check.c: scalar operations, keeping the parenthesization of the pair sum
    and the subtract-from-one weights distinct from the C++ formulas. -/
namespace CChecker

structure Radial where
  X : ℝ
  P1 : ℝ
  P2 : ℝ
  g1 : ℝ
  g2 : ℝ
  j1 : ℝ
  vr : ℝ

def a3 (r : ℝ) := (2 * a * b3) * (r * Real.sqrt r)
def den (r : ℝ) := (d1 r + d2 r) + (a3 r + d4 r)
def h (r : ℝ) := (1 + ((d2 r + 2 * a3 r) + 3 * d4 r) / den r) / 2
def pairs (r : ℝ) := d1 r * (d2 r + (4 * a3 r + 9 * d4 r)) +
  (d2 r * (a3 r + 4 * d4 r) + a3 r * d4 r)
def h1 (r : ℝ) := pairs r / (4 * (den r)^2)
def ell (r : ℝ) := Real.log (1 + 1 / den r)
def f (r : ℝ) := 1 / (1 + den r)
def ell1 (r : ℝ) := -(h r * f r)
def ell2 (r : ℝ) := f r * ((h r)^2 * (1 - f r) - h1 r)
def cp (r : ℝ) := pc * ((1 + alpha * r) * ell r)
def cp1 (r : ℝ) := pc * ((alpha * r) * ell r + (1 + alpha * r) * ell1 r)
def cp2 (r : ℝ) := pc * ((alpha * r) * (ell r + 2 * ell1 r) + (1 + alpha * r) * ell2 r)

def radial (r : ℝ) : Radial :=
  let x := Real.exp (cp r) - 1
  let ratio := 1 + 1 / x
  let g := ratio * cp1 r
  ⟨x, cp1 r, cp2 r, g, ratio * cp2 r - g^2 / (1 + x), -(1 + g), ve / r⟩

def H (t : ℝ) := Real.log (1 + t) * (1 + 1 / t)

/-- qvalue takes the initialized radial struct by value. -/
def qvalue (R : Radial) (s : ℝ) :=
  let y := (R.vr / R.X) * s^2
  let yp := 1 + y
  let m0 := 1 / yp
  let mu := 1 - m0
  let z := (1 + R.X) * (y * yp)
  let w0 := 1 / (1 + z)
  let wz := 1 - w0
  let t := R.X * w0
  let W0 := 1 / (1 + t)
  let wt := t / (1 + t)
  let B1 := R.P1 + R.j1 * (1 + mu)
  let B2 := (R.P2 - R.g2 * (1 + mu)) + R.j1^2 * (mu * m0)
  let t1 := R.g1 - wz * B1
  let t2 := R.g2 - wz * (B2 + w0 * B1^2)
  let B := 2 * H t + (3 * t1 + (t2 + W0 * t1^2))
  C * (wt * B)
end CChecker

/-- Composition of check.c's radial and qvalue. -/
def qCReal (r s : ℝ) := CChecker.qvalue (CChecker.radial r) s

private theorem comp_dual {v : ℝ} (hv : 0 ≤ v) : 1 - comp v = weight v := by
  unfold comp weight
  field_simp [show 1 + v ≠ 0 by positivity]
  ring

private theorem radial_eq {r : ℝ} (hr : 0 < r) :
    CChecker.radial r = ⟨X r, P1 r, P2 r, g1 r, g2 r, j r, ve / r⟩ := by
  have hd := D_pos hr
  have ha : CChecker.a3 r = d3 r := by unfold CChecker.a3 d3; ring
  have hD : CChecker.den r = D r := by rw [CChecker.den, ha, D]; ring
  have hh : CChecker.h r = mean r := by
    rw [CChecker.h, ha, hD, mean]
    ring
  have hv : CChecker.h1 r = variance r := by
    rw [CChecker.h1, CChecker.pairs, ha, hD, variance]
    field_simp [hd.ne']
    ring
  have hL : CChecker.ell r = L r := by rw [CChecker.ell, hD, L]
  have hf : CChecker.f r = comp (D r) := by rw [CChecker.f, hD, comp]
  have hL1 : CChecker.ell1 r = L1 r := by rw [CChecker.ell1, hh, hf, L1]; ring
  have hL2 : CChecker.ell2 r = L2 r := by
    rw [CChecker.ell2, hf, hh, hv, comp_dual hd.le, L2]
    ring
  have hp : CChecker.cp r = P r := by rw [CChecker.cp, hL, P]; ring
  have hp1 : CChecker.cp1 r = P1 r := by rw [CChecker.cp1, hL, hL1, P1]
  have hp2 : CChecker.cp2 r = P2 r := by rw [CChecker.cp2, hL, hL1, hL2, P2]
  have hj : -(1 + g1 r) = j r := by unfold j; ring
  simp only [CChecker.radial, hp, hp1, hp2]
  exact congrArg (fun a => CChecker.Radial.mk (X r) (P1 r) (P2 r) (g1 r) (g2 r) a (ve / r)) hj

theorem qCReal_eq_stable {r : ℝ} (hr : 0 < r) (s : ℝ) :
    qCReal r s = qStable r s := by
  have hy : (ve / r / X r) * s^2 = Y r s := by
    unfold Y
    field_simp [hr.ne', (X_pos hr).ne']
  have hm : 1 - 1 / (1 + Y r s) = m r s := comp_dual (Y_nonneg hr s)
  have hz : (1 + X r) * (Y r s * (1 + Y r s)) = Z r s := by unfold Z; ring
  have hw : 1 - 1 / (1 + Z r s) = w r s := comp_dual (Z_nonneg hr s)
  have hx : X r * (1 / (1 + Z r s)) = T r s := rfl
  have hb : P1 r + j r * (1 + m r s) = b r s := rfl
  have hb2 : P2 r - g2 r * (1 + m r s) + j r ^ 2 * (m r s * (1 / (1 + Y r s))) = bDot r s := by
    unfold bDot comp
    ring
  have ht1 : g1 r - w r s * b r s = t1 r s := rfl
  have ht2 : g2 r - w r s * (bDot r s + (1 / (1 + Z r s)) * (b r s)^2) = t2 r s := rfl
  have hT := T_pos hr s
  have hH : W r s * CChecker.H (T r s) = F r s := by
    unfold W weight CChecker.H F
    field_simp [hT.ne', show 1 + T r s ≠ 0 by positivity]
    ring
  simp only [qCReal, radial_eq hr, CChecker.qvalue, hy, hm, hz, hw, hx, hb, hb2, ht1, ht2]
  change C * (W r s * (2 * CChecker.H (T r s) +
    (3 * t1 r s + (t2 r s + comp (T r s) * (t1 r s)^2)))) = _
  rw [qStable, F1, F2, ← hH]
  ring

end PBE
