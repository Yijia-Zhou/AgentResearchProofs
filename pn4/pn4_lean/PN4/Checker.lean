import PN4.CapLeaf
import PN4.CertificateDomain
import PN4.EqualityChecker
import PN4.CertificateCover

namespace PN4
open Certificate
set_option maxHeartbeats 600000
attribute [local irreducible] S V5 chartState family Certificate.contains

/-- Internal split axes and three classes of independently checkable leaf witnesses.
At a cap the label and its rounded row are checked together. -/
inductive ProofTree where
  | split (axis : Fin 8) (left right : ProofTree)
  | strict (weights : List Weight)
  | domain (test : Domain.Test)
  | cap (center : Equality.Label) (row : Local.CapBoxes.IntRow) (u h : Nat)

def verifyBox (b : Box) : ProofTree → Bool
  | .split j l r => verifyBox (half b j false) l && verifyBox (half b j true) r
  | .strict ws => strictCheck b ws && ws.all logCalibrated
  | .domain t => Domain.check b t
  | .cap l r u h => Local.CapBoxes.calibrated l r && Local.CapBoxes.intCheck r b u h

def BoxSafe (b : Box) : Prop := ∀ x, contains b x → Domain.Eligible x →
    chartState x ∉ family → V5 < S (chartState x)

theorem split_safe {b : Box} (hb : b.length=8) (j : Fin 8)
    (hl : BoxSafe (half b j false)) (hr : BoxSafe (half b j true)) : BoxSafe b := by
  intro x hx he hf
  obtain h|h := closed_split hb j hx
  · exact hl x h he hf
  · exact hr x h he hf

theorem verifyBox_sound (b : Box) (t : ProofTree) (hb : b.length=8) (h : verifyBox b t = true) :
    BoxSafe b := by
  induction t generalizing b with
  | split j l r ihl ihr =>
    change (_ && _) = true at h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact split_safe hb j (ihl _ (by simpa [half] using hb) hl) (ihr _ (by simpa [half] using hb) hr)
  | strict ws =>
    change (strictCheck b ws && ws.all logCalibrated) = true at h
    obtain ⟨hc,hl⟩ := Bool.and_eq_true_iff.mp h
    intro x hx _ _
    unfold chartState chartVec
    exact strictCheck_sound hc (List.all_eq_true.mp hl) x hx
  | domain t =>
    intro x hx he _
    exact (Domain.check_excludes h hx he).elim
  | cap l r u h' =>
    change (Local.CapBoxes.calibrated l r && Local.CapBoxes.intCheck r b u h') = true at h
    obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp h
    intro x hx _ hf
    exact capLeaf_strict l (Local.CapBoxes.intCheck_sound hc hr hx).2 hf

end PN4




