import PN4.CrossLeafAtBoxFinish
import PN4.CrossLeafTotalsCore
import PN4.EqualityGridSound
import PN4.Checker

namespace PN4.CrossLeaf.Full
open PN4.Certificate
set_option maxHeartbeats 80000
attribute [local irreducible] StrictFast.gridRows StrictFast.readGrid StrictFast.mid StrictFast.width
  PN4.StrictFinish.finish scalarEnergy scalarIndex atBox looseNorm directionSum

private theorem energy_nonneg (m : Fin 8 → Int) (k : Fin 30) : 0 ≤ scalarEnergy m k := by
  unfold scalarEnergy Certificate.sq
  exact Int.ediv_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by decide : (0:Int)≤T)

private theorem reading_weight (w : Nat → Nat) (m : Fin 8 → Int) (N : Nat) :
    (∑ k : Fin 30, (scalarReading (fun q => (w q:Int)) m N k).weight) =
      (weightSum w m N : Int) := by
  unfold weightSum
  rw [Nat.cast_sum]
  rfl

private theorem reading_energy (w : Nat → Nat) (m : Fin 8 → Int) (N : Nat) :
    (∑ k : Fin 30, (scalarReading (fun q => (w q:Int)) m N k).energy) =
      (energySum w m N : Int)-14*weightSum w m N := by
  unfold energySum weightSum
  rw [Nat.cast_sum,Nat.cast_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change (rowWeight w m N k : Int) * (scalarEnergy m k - 14) =
    (↑((scalarEnergy m k).toNat*rowWeight w m N k):Int) - 14*rowWeight w m N k
  rw [Int.natCast_mul,Int.toNat_of_nonneg (energy_nonneg m k)]
  ring

theorem gridCheck_atBox_eq (w : Nat → Nat) (n : Nat) (ms hs : List Nat) (i : Fin n) :
    let m := atMid ms i.val
    let N := looseNorm m
    StrictFast.gridCheck (fun q => (w q:Int)) (atBox n ms hs i) =
      PN4.StrictFinish.finish (atBox n ms hs i) (weightSum w m N)
        ((energySum w m N : Int)-14*weightSum w m N) (directionSum w m N) true := by
  have M : StrictFast.mid (atBox n ms hs i) = atMid ms i.val := funext (fun j => atBox_mid n ms hs i j)
  simp only [PN4.StrictFinish.gridCheck_eq_finish,gridRows_sum,
    gridRows_ok _ (fun k => Int.natCast_nonneg (w k)),M,←tickNorm_cast,reading_weight,reading_energy]
  unfold directionSum
  rfl

attribute [local irreducible] BoxSafe V5 S chartState chartVec normalized family contains

theorem boxSafe_of_scalar (w : Nat → Nat)
    (cal : ∀ k : Nat, 1 ≤ k → k ≤ 262144 → logCalibrated ⟨k,(w k:Int)⟩ = true)
    (n : Nat) (ms hs : List Nat) (i : Fin n)
    (ok : let m := atMid ms i.val
          let N := looseNorm m
          PN4.StrictFinish.finish (atBox n ms hs i) (weightSum w m N)
            ((energySum w m N:Int)-14*weightSum w m N) (directionSum w m N) true = true) :
    BoxSafe (atBox n ms hs i) := by
  unfold BoxSafe;intro x hx _ _;unfold chartState chartVec
  exact StrictFast.gridCheck_sound (b:=atBox n ms hs i) (x:=x) (fun q => (w q:Int)) cal
    ((gridCheck_atBox_eq w n ms hs i).trans ok) hx

end PN4.CrossLeaf.Full
