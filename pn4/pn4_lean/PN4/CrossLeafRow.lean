import PN4.CrossLeafGridCell
import PN4.CrossLeafRowMeasure

namespace PN4.CrossLeaf.Full
open PN4.Certificate
set_option maxHeartbeats 30000
attribute [local irreducible] pack ops sourceRow scalarAmp scalarEnergy indexNat atMid

theorem indexCell_correct (m : Fin 8 → Int) (N : Nat) (k : Fin 30) :
    indexCell m N k = (scalarIndex m N k).toNat := by
  unfold indexCell scalarIndex energyNat
  exact indexNat_toNat (scalarEnergy m k) N (scalarEnergy_zero_le m k)

def WeightHom (weightFn : Ops → Nat → Nat) (w : Nat → Nat) (n : Nat) : Prop :=
  (∀ f : Fin n → Nat, (∀ i, 1≤f i ∧ f i≤262144) →
    weightFn (ops n) (pack f) = pack (fun i => w (f i))) ∧
  ∀ ix : Nat, 1 ≤ ix → ix ≤ 262144 → w ix < radix

structure RowFields {n} (weight : Nat → Nat) (m : Fin n → Fin 8 → Int) (N : Fin n → Nat)
    (k : Fin 30) (a b : Total) : Prop where
  weightNarrow : ∀ i, weight (indexCell (m i) (N i) k) < 2^24
  energyNarrow : ∀ i, energyNat (m i) k < 2^32
  weightEq : b.weight = a.weight+pack (fun i => weight (indexCell (m i) (N i) k))
  energyEq : b.energy = a.energy+pack (fun i => energyNat (m i) k*weight (indexCell (m i) (N i) k))
  dirsEq : b.dirs = a.dirs.zipWith (fun old term => old+term)
    (List.ofFn fun j : Fin 8 => pack (fun i =>
      (2^32+scalarDir (m i) k j).toNat*weight (indexCell (m i) (N i) k)))

end PN4.CrossLeaf.Full
