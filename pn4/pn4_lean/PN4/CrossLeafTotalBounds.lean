import PN4.CrossLeafTotalsCore

namespace PN4.CrossLeaf.Full
open PN4.Certificate
set_option maxHeartbeats 60000
attribute [local irreducible] pack sourceRow ops scalarDir scalarEnergy atMid weightSum energySum directionSum rowWeight prefixSum dBias totalOf

def prefixTotal {n} (m : Fin n → Fin 8 → Int) (N : Fin n → Nat) (w : Nat → Nat) (nrows : Nat) : Total :=
  let v i k := rowWeight w (m i) (N i) k
  ⟨pack (fun i => prefixSum (v i) nrows),
   pack (fun i => prefixSum (fun k => (scalarEnergy (m i) k).toNat*v i k) nrows),
   List.ofFn fun j : Fin 8 => pack (fun i =>
     prefixSum (fun k => (2^32+scalarDir (m i) k j).toNat*v i k) nrows)⟩

theorem prefixTotal_zero {n} (m : Fin n → Fin 8 → Int) (N : Fin n → Nat) (w : Nat → Nat) :
    prefixTotal m N w 0 = ⟨0,0,List.replicate 8 0⟩ := by
  have pz : pack (fun _ : Fin n => 0) = 0 := pack_zero n
  simp only [prefixTotal,prefixSum_zero,pz,List.ofFn_const]

theorem total_bounds {n} (m : Fin n → Fin 8 → Int) (N : Fin n → Nat) (w : Nat → Nat)
    (hm : ∀ i j, |m i j| ≤ J)
    (hw : ∀ i k,rowWeight w (m i) (N i) k < 2^24)
    (he : ∀ i k,(scalarEnergy (m i) k).toNat < 2^32) :
    RowsResult w m N (prefixTotal m N w 30) := by
  have hwbound (i) : weightSum w (m i) (N i)<2^29 := by
    unfold weightSum
    calc
      _ ≤ ∑ _ : Fin 30, 2^24 := Finset.sum_le_sum fun k _ => (hw i k).le
      _ < _ := by norm_num
  have hebound (i) : energySum w (m i) (N i)<2^61 := by
    unfold energySum
    calc
      _ ≤ ∑ _ : Fin 30, 2^32*2^24 := Finset.sum_le_sum fun k _ => Nat.mul_le_mul (he i k).le (hw i k).le
      _ < _ := by norm_num
  have hdbound (i j) : |directionSum w (m i) (N i) j| ≤ 2^30*(weightSum w (m i) (N i):Int) := by
    unfold directionSum weightSum
    rw [Nat.cast_sum,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),mul_comm (2^30:ℤ)]
    exact mul_le_mul_of_nonneg_left ((scalarDir_bound (hm i) k j).trans (by decide)) (Int.natCast_nonneg _)
  refine ⟨?_,hwbound,hebound,hdbound⟩
  simp only [prefixTotal,prefixSum_all,totalOf,energySum,weightSum]
  apply congrArg (fun d => Total.mk _ _ d)
  apply congrArg List.ofFn
  funext j
  apply congrArg (@pack n)
  funext i
  have h (k : Fin 30) : 0 ≤ 2^32+scalarDir (m i) k j := by have := (abs_le.mp (scalarDir_bound (hm i) k j)).1;omega
  have hcast := dBias_cast (hdbound i j)
  unfold weightSum at hcast
  apply Nat.cast_injective (R:=Int)
  rw [hcast,Nat.cast_sum]
  simp only [Int.natCast_mul,Int.toNat_of_nonneg (h _)]
  unfold directionSum
  rw [Nat.cast_sum,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro k _;ring

end PN4.CrossLeaf.Full
