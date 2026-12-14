import PN4.Statement
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

namespace PN4.Equality

private theorem prim : IsPrimitiveRoot omega 5 := by
  simpa [omega] using Complex.isPrimitiveRoot_exp 5 (by decide)

private theorem fifth : omega ^ 5 = 1 := prim.pow_eq_one
private theorem fourth : omega ^ 4 = -1 - omega - omega ^ 2 - omega ^ 3 := by
  have := prim.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at this
  linear_combination this

private theorem conjOmega : star omega = omega ^ 4 := by
  have h : star omega = omega⁻¹ := by
    rw [omega, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp [map_ofNat]
    ring
  rw [h, inv_eq_of_mul_eq_one_right]
  linear_combination fifth

/-- Four integer coordinates relative to 1, ω, ω², ω³. -/
structure Cy where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

noncomputable def ev (u : Cy) : ℂ :=
  u.a + u.b * omega + u.c * omega^2 + u.d * omega^3

def add (u v : Cy) : Cy := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩
def sub (u v : Cy) : Cy := ⟨u.a-v.a,u.b-v.b,u.c-v.c,u.d-v.d⟩
def smul (m : Int) (u : Cy) : Cy := ⟨m*u.a,m*u.b,m*u.c,m*u.d⟩

def mul (u v : Cy) : Cy :=
  let e := u.b*v.d+u.c*v.c+u.d*v.b
  ⟨u.a*v.a+u.c*v.d+u.d*v.c-e, u.a*v.b+u.b*v.a+u.d*v.d-e,
   u.a*v.c+u.b*v.b+u.c*v.a-e, u.a*v.d+u.b*v.c+u.c*v.b+u.d*v.a-e⟩

def conj (u : Cy) : Cy := ⟨u.a-u.b,-u.b,u.d-u.b,u.c-u.b⟩
def root : I5 → Cy := ![⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩,⟨-1,-1,-1,-1⟩]

@[simp] theorem ev_add (u v : Cy) : ev (add u v) = ev u + ev v := by simp [ev,add]; ring
@[simp] theorem ev_sub (u v : Cy) : ev (sub u v) = ev u - ev v := by simp [ev,sub]; ring
@[simp] theorem ev_smul (m : Int) (u : Cy) : ev (smul m u) = m * ev u := by simp [ev,smul]; ring
@[simp] theorem ev_mul (u v : Cy) : ev (mul u v) = ev u * ev v := by
  simp [ev,mul]
  linear_combination -(u.b*v.d+u.c*v.c+u.d*v.b : ℂ)*fourth -
    (u.c*v.d+u.d*v.c+(u.d:ℂ)*v.d*omega)*fifth

@[simp] theorem ev_conj (u : Cy) : ev (conj u) = star (ev u) := by
  simp [ev,conj,conjOmega,←pow_mul]
  linear_combination -(u.b:ℂ)*fourth - ((u.c:ℂ)*omega^3 + u.d*omega^7 + u.d*omega^2)*fifth

@[simp] theorem ev_root (i : I5) : ev (root i) = omega ^ i.val := by
  fin_cases i <;> norm_num [root,ev, fourth] <;> ring

theorem real_omega : omega.re = (Real.sqrt 5 - 1)/4 := by
  have hangle : omega = Complex.exp (((2*Real.pi/5 : ℝ) : ℂ) * Complex.I) := by
    unfold omega
    push_cast
    ring_nf
  rw [hangle, Complex.exp_ofReal_mul_I_re, show 2*Real.pi/5 = 2*(Real.pi/5) by ring,
    Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

/-- Exact coefficient vector for √5. -/
def radical : Cy := ⟨-1,0,-2,-2⟩
theorem ev_radical : ev radical = ↑(Real.sqrt 5) := by
  have h : omega + star omega = (2 * omega.re : ℝ) := by
    apply Complex.ext <;> simp [Complex.star_def] <;> ring
  have h' : (Real.sqrt 5 : ℂ) = 1 + 2 * (omega + star omega) := by
    rw [h, real_omega]
    push_cast
    ring
  rw [h', conjOmega, fourth]
  norm_num [ev,radical]
  ring

end PN4.Equality

