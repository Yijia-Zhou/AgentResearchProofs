module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter
open scoped Topology

namespace PBE
/-- Pull a log-radius derivative back to a neighborhood in the open positive ray. -/
theorem from_log_radius {f g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ x, HasDerivAt (fun t => f (Real.exp t)) (g (Real.exp x)) x) :
    HasDerivAt f (g r / r) r := by
  have hc := (h (Real.log r)).comp r (Real.hasDerivAt_log hr.ne')
  rw [Real.exp_log hr] at hc
  apply HasDerivAt.congr_of_eventuallyEq (by simpa [div_eq_mul_inv] using hc)
  filter_upwards [lt_mem_nhds hr] with z hz
  exact congrArg f (Real.exp_log hz).symm

/-- Ordinary first and second derivatives, obtained by differentiating on an open neighborhood. -/
theorem radial_second {f u v w : ℝ → ℝ} (c : ℝ)
    (he : ∀ z, 0 < z → f z = c*z*u z)
    (hu : ∀ x, HasDerivAt (fun t => u (Real.exp t)) (v (Real.exp x)) x)
    (hv : ∀ x, HasDerivAt (fun t => v (Real.exp t)) (w (Real.exp x)) x)
    {r : ℝ} (hr : 0 < r) :
    r*deriv (deriv f) r + 2*deriv f r = c*(2*u r + 3*v r + w r) := by
  have hfirst (z : ℝ) (hz : 0 < z) : HasDerivAt f (c*(u z + v z)) z := by
    have h := (((hasDerivAt_id z).const_mul c).mul (from_log_radius hz hu))
    have hd : c*1*u z + c*id z*(v z/z) = c*(u z+v z) := by
      simp only [id_eq]
      field_simp
    rw [← hd]
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hz] with x hx
    exact he x hx
  have hsecond : HasDerivAt (deriv f) (c*(v r/r+w r/r)) r := by
    apply (((from_log_radius hr hu).add (from_log_radius hr hv)).const_mul c).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with x hx
    exact (hfirst x hx).deriv
  rw [hsecond.deriv, (hfirst r hr).deriv]
  field_simp
  ring
end PBE
