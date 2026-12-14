module

public import PBE.Spec
public import PBE.Radial
public import PBE.PW
public import PBE.Gradient
public import PBE.Checkers

@[expose] public section

noncomputable section
namespace PBE

theorem qSpec_eq_stable {r : ℝ} (hr : 0 < r) (s : ℝ) : qSpec r s = qStable r s := by
  have h (x : ℝ) := gradient_derivatives x s (pw_P x) (pw_P1 x) (pw_X x) (pw_g1 x)
  exact radial_second (u := fun z => F z s) (v := fun z => F1 z s) (w := fun z => F2 z s)
    C (fun z hz => fcSpec_eq hz s) (fun x => (h x).1) (fun x => (h x).2) hr

/-- Fixed-s radial second derivative of the untruncated unpolarized PBE correlation. -/
theorem qSpec_eq_checkers (r s : ℝ) (hr : 0 < r) (_hs : 0 ≤ s) :
    qSpec r s = qCppReal r s ∧ qSpec r s = qCReal r s := by
  exact ⟨(qSpec_eq_stable hr s).trans (qCppReal_eq_stable hr s).symm,
    (qSpec_eq_stable hr s).trans (qCReal_eq_stable hr s).symm⟩

theorem F_zero (r : ℝ) : F r 0 = P r := by
  simp [F, T, comp, Z, Y, X]

/-- On the entire zero-gradient axis the PW term alone supplies the energy and its derivatives. -/
theorem qSpec_zero (r : ℝ) (hr : 0 < r) :
    qSpec r 0 = C*(2*P r + 3*P1 r + P2 r) ∧
    qSpec r 0 = qCppReal r 0 ∧ qSpec r 0 = qCReal r 0 := by
  refine ⟨?_, qSpec_eq_checkers r 0 hr le_rfl⟩
  apply radial_second (u := P) (v := P1) (w := P2) C _ pw_P pw_P1 hr
  intro z hz
  rw [fcSpec_eq hz, F_zero]

end PBE
