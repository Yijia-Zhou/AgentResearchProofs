import PN4.CertificateDomainInt

namespace PN4.DomainInt

theorem appendVerified (xs ys : List Nat) (hx : xs.all verify = true)
    (hy : ys.all verify = true) : (List.append xs ys).all verify = true := by
  change (xs ++ ys).all verify = true
  simp only [List.all_append, hx, hy, Bool.true_and]

#print axioms appendVerified
end PN4.DomainInt
