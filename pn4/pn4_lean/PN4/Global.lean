import PN4.Checker
import PN4.CertificateEligible

namespace PN4
attribute [local irreducible] S V5 chartState family Certificate.contains

theorem safe_global (hs : BoxSafe Certificate.root) :
    GlobalBound ∧ EqualityClassification ∧ EqualityCount := by
  refine reduction.mpr ?_
  intro z hz hn hp
  obtain ⟨x,hx,ha,hf,he,hsmall⟩ := chartRepresentative z hz hn hp
  exact lt_of_lt_of_eq (hs x hx (Certificate.Domain.eligible_of_chart ha hsmall) hf) he

/-- This is the soundness theorem, quantified over arbitrary witness trees.
The separate finite obligation is a closed proof of verifyBox root witness = true. -/
theorem checked_global (t : ProofTree) (h : verifyBox Certificate.root t = true) :
    GlobalBound ∧ EqualityClassification ∧ EqualityCount :=
  safe_global (verifyBox_sound Certificate.root t (by decide) h)

end PN4
