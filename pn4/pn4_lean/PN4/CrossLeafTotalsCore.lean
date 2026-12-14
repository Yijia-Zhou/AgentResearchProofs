import PN4.CrossLeafShape
import PN4.CrossLeafFinishSound

namespace PN4.CrossLeaf.Full
open PN4.Certificate

/-- The four ordinary scalar sums represented in one row batch. -/
def rowWeight (w : Nat → Nat) (m : Fin 8 → Int) (N : Nat) (k : Fin 30) : Nat :=
  w (scalarIndex m N k).toNat

def weightSum (w : Nat → Nat) (m : Fin 8 → Int) (N : Nat) : Nat :=
  ∑ k : Fin 30, rowWeight w m N k

def energySum (w : Nat → Nat) (m : Fin 8 → Int) (N : Nat) : Nat :=
  ∑ k : Fin 30, (scalarEnergy m k).toNat * rowWeight w m N k

def directionSum (w : Nat → Nat) (m : Fin 8 → Int) (N : Nat) (j : Fin 8) : Int :=
  ∑ k : Fin 30, (rowWeight w m N k : Int) * scalarDir m k j

structure RowsResult {n} (w : Nat → Nat) (m : Fin n → Fin 8 → Int) (N : Fin n → Nat)
    (s : Total) : Prop where
  total : s = totalOf (fun i => weightSum w (m i) (N i)) (fun i => energySum w (m i) (N i))
    (fun i => directionSum w (m i) (N i))
  weightBound : ∀ i, weightSum w (m i) (N i) < 2^29
  energyBound : ∀ i, energySum w (m i) (N i) < 2^61
  directionBound : ∀ i j, |directionSum w (m i) (N i) j| ≤ 2^30*(weightSum w (m i) (N i):Int)

end PN4.CrossLeaf.Full
