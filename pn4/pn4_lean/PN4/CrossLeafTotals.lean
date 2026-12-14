import PN4.CrossLeafRowStep
import PN4.CrossLeafTotalBounds

namespace PN4.CrossLeaf.Full
open PN4.Certificate
set_option maxHeartbeats 200000
attribute [local irreducible] pack sourceRow ops scalarDir scalarEnergy atMid weightSum energySum directionSum rowWeight prefixSum totalOf

private theorem cell_weight (w : Nat → Nat) (m : Fin 8 → Int) (N : Nat) (k : Fin 30) :
    w (indexCell m N k) = rowWeight w m N k := by rw [rowWeight,indexCell_correct]

private theorem prefixTotal_step {n} (m : Fin n → Fin 8 → Int) (N : Fin n → Nat) (w : Nat → Nat)
    (k : Fin 30) (s : Total) (H : RowFields w m N k (prefixTotal m N w k.val) s) :
    s = prefixTotal m N w (k.val+1) := by
  have hw := H.weightEq
  have he := H.energyEq
  have hd := H.dirsEq
  simp only [cell_weight] at hw he hd
  dsimp only [prefixTotal,energyNat] at hw he hd ⊢
  simp only [prefixSum_step,pack_add,zipWithFn] at hw he hd ⊢
  cases s
  simp_all only

theorem readRows_result {n} (fn : Ops → Nat → Nat) (w : Nat → Nat) (H : WeightHom fn w n)
    (mids : List Nat) (hlen : mids.length=8)
    (canonical : ∀ j : Fin 8, pack (fun i : Fin n => slot (mids.getD j.val 0) i.val) =
      mids.getD j.val 0) (hm : ∀ (i : Fin n) j, |atMid mids i j| ≤ J)
    (N : Fin n → Nat) (hN : ∀ i,0<N i ∧ N i<2^32) (s : Total)
    (success : readRows (fun p ix _ => fn p ix) false (ops n) (signedRowMids n mids) (pack N)
      Samples.rows (List.replicate 30 0) (List.replicate 30 0) ⟨0,0,List.replicate 8 0⟩ = some s) :
    RowsResult w (fun i => atMid mids i) N s := by
  let m (i : Fin n) := atMid mids i.val
  let P (t : Nat) (v : Total) :=
    v = prefixTotal m N w t ∧ ∀ (i : Fin n) (k : Fin 30),k.val<t →
      rowWeight w (m i) (N i) k < 2^24 ∧ energyNat (m i) k < 2^32
  have h₀ : P 0 ⟨0,0,List.replicate 8 0⟩ :=
    ⟨(prefixTotal_zero m N w).symm,fun _ _ h => by omega⟩
  have step (k : Fin 30) (a b : Total) (ha : P k.val a)
      (hs : rowStep (fun p ix _ => fn p ix) false (ops n) (signedRowMids n mids) (pack N)
        a (sourceRow k) 0 0 = some b) : P (k.val+1) b := by
    obtain ⟨rfl,prior⟩ := ha
    have Hk := rowStep_sound fn w H mids hlen canonical hm N hN k _ b (by simp [prefixTotal]) hs
    refine ⟨prefixTotal_step m N w k b Hk,?_⟩
    intro i t ht
    by_cases h : t.val < k.val
    · exact prior i t h
    · obtain rfl : t = k := Fin.ext (by omega)
      exact ⟨by simpa only [indexCell_correct,rowWeight] using Hk.weightNarrow i,Hk.energyNarrow i⟩
  have hout := readRows_induct _ false (ops n) (signedRowMids n mids) (pack N) P step h₀ success
  obtain ⟨rfl,hb⟩ := hout
  exact total_bounds m N w hm (fun i k => (hb i k k.isLt).1) (fun i k => (hb i k k.isLt).2)

end PN4.CrossLeaf.Full
