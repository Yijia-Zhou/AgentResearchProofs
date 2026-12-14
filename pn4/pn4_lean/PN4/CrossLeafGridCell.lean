import PN4.CrossLeafGridSound
namespace PN4.CrossLeaf.Full
attribute [local irreducible] indexNat PN4.Certificate.up PN4.Certificate.K
set_option maxHeartbeats 10000

private theorem projected_equality {a : Nat} {b : Int} (h : (a:Int)=b) : a=b.toNat :=
  congrArg Int.toNat h

theorem indexNat_toNat (s : Int) (N : Nat) (hs : 0≤s) :
    indexNat s.toNat N =
      (min PN4.Certificate.K (max 1 (PN4.Certificate.up ((s+14)*8*PN4.Certificate.K) (N:Int)))).toNat := by
  have H := indexNat_source s.toNat N
  have e : (s.toNat:Int) = s := Int.toNat_of_nonneg hs
  rw [e] at H
  exact projected_equality H

end PN4.CrossLeaf.Full
