import PN4.CrossLeafGridFinish
import PN4.CrossLeafRunSound
import PN4.CrossLeafTotals

namespace PN4.CrossLeaf.Full
open PN4.Certificate
set_option maxHeartbeats 500000
attribute [local irreducible] PN4.BoxSafe PN4.StrictFinish.finish weightSum energySum directionSum

/-- The verifier for an arbitrary certified integer weight function, with the
original 30 measured rows, eight chart directions, and each decoded closed box. -/
theorem runBatch_safe (fn : Ops → Nat → Nat) (w : Nat → Nat)
    (n : Nat) (ms hs : List Nat) (rad : Nat) (hom : WeightHom fn w n)
    (cal : ∀ k : Nat, 1 ≤ k → k ≤ 262144 → logCalibrated ⟨k,(w k:Int)⟩ = true)
    (ok : runBatch (fun p ix _ => fn p ix) false
      ⟨n,ms,hs,rad,List.replicate 30 0,List.replicate 30 0⟩ = true) (i : Fin n) :
    PN4.BoxSafe (atBox n ms hs i) := by
  let b : Batch := ⟨n,ms,hs,rad,List.replicate 30 0,List.replicate 30 0⟩
  let m (i : Fin n) := atMid ms i.val
  let N (i : Fin n) := looseNorm (m i)
  apply boxSafe_of_scalar w cal n ms hs i
  apply runBatch_finish (fun p ix _ => fn p ix) false b
    (fun k => weightSum w (m k) (N k)) (fun k => energySum w (m k) (N k))
    (fun k => directionSum w (m k) (N k)) _ ok i
  intro s hlen hm hc hd hr
  have RD : readRows (fun p ix _ => fn p ix) false (ops n) (signedRowMids n ms) (pack N)
      Samples.rows (List.replicate 30 0) (List.replicate 30 0) ⟨0,0,List.replicate 8 0⟩ = some s := by
    change readRows (fun p ix _ => fn p ix) false (ops n) (signedRowMids n ms) (normWord b)
      Samples.rows (List.replicate 30 0) (List.replicate 30 0) ⟨0,0,List.replicate 8 0⟩ = some s at hr
    rwa [hd] at hr
  have X := readRows_result fn w hom ms hlen hc hm N (fun k => looseNorm_bounds (m k) (hm k)) s RD
  exact ⟨X.total,X.weightBound,X.energyBound,X.directionBound⟩

end PN4.CrossLeaf.Full