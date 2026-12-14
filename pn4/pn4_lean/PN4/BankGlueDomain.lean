import PN4.BankGlue
import PN4.CertificateDomainIntSound

namespace PN4.BankGlue
open Certificate
set_option maxHeartbeats 600000
attribute [local irreducible] BoxSafe V5 S chartState family contains DomainInt.verify DomainInt.bounds

private theorem domainRecordSafe (p : Nat) (ok : DomainInt.verify p = true) :
    BoxSafe (List.ofFn (DomainInt.bounds p)) := by
  unfold BoxSafe
  intro x hx eligible _
  have excluded : ¬ Domain.Eligible x := Domain.fast_packed_excludes (p := p) (x := x) ok hx
  exact False.elim (excluded eligible)

def domainSlice (src : List Nat) (ok : src.all DomainInt.verify = true) (start size : Nat) : Checked :=
  slice src (fun p : Nat => List.ofFn (DomainInt.bounds p))
    (fun p hp => domainRecordSafe p ((List.all_eq_true (l := src) (p := DomainInt.verify)).mp ok p hp))
    start size

end PN4.BankGlue
