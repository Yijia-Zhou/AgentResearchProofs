import PN4.CrossLeafComputed
import PN4.CrossLeafOps

namespace PN4.CrossLeaf.Full

/-- Scalar coefficient tuple, little endian in four adjacent 32-bit fields. -/
def coefficientTuple (j : Nat) : Nat :=
  LogModel.c0[j]!.toNat + (LogModel.c1[j]!.toNat <<< 32) +
  (LogModel.c2[j]!.toNat <<< 64) + (LogModel.c3[j]!.toNat <<< 96)

private theorem coeffs_eq : coeffs = (List.range 16).map coefficientTuple := rfl

private def group {n} (x : Fin n → Nat) (k label : Nat) : Nat :=
  pack (fun i => if x i / 2^k = label then 1 else 0)

private def fork (test flag : Nat) : List Nat := [flag - (flag &&& test),flag &&& test]
private def round (unit bits k : Nat) (parts : List Nat) : List Nat :=
  parts.flatMap (fork ((bits >>> k) &&& unit))

private theorem fork_group {n} (x : Fin n → Nat) (hx : ∀ i, x i < radix) (k l : Nat) (hk : k<128) :
    fork ((pack x >>> k) &&& copies n 1) (group x (k+1) l) =
      [group x k (2*l),group x k (2*l+1)] := by
  let f := fun i => if x i / 2^(k+1) = l then 1 else 0
  let v := fun i => (x i >>> k)%2
  have hf (i) : f i < radix := by dsimp [f];split <;> decide
  have hv (i) : v i < radix := (Nat.mod_lt _ (by decide : 0<2)).trans (by decide)
  have htest : ((pack x >>> k) &&& copies n 1) = pack v := by exact flags_pack x hx k hk
  have pair (i) : ((f i) &&& (v i)) = (if x i / 2^k = 2*l+1 then 1 else 0) ∧
      f i - (f i &&& v i) = (if x i / 2^k = 2*l then 1 else 0) := by
    have H : x i / 2^(k+1) = (x i / 2^k)/2 := by rw [pow_succ,Nat.div_div_eq_div_mul]
    dsimp [f,v];rw [H,Nat.shiftRight_eq_div_pow]
    by_cases e : x i / 2^k / 2 = l
    · simp only [if_pos e,Nat.one_and_eq_mod_two,Nat.mod_mod]
      split_ifs <;> omega
    · simp only [if_neg e,Nat.zero_and,Nat.sub_self]
      split_ifs <;> omega
  have le (i) : (f i &&& v i) ≤ f i := Nat.and_le_left
  unfold fork group
  rw [htest,pack_and _ _ hf hv,←pack_sub f _ le]
  have ha : (fun i => f i &&& v i) = (fun i => if x i/2^k=2*l+1 then 1 else 0) := funext (fun i => (pair i).1)
  have hb : (fun i => f i - (f i &&& v i)) = (fun i => if x i/2^k=2*l then 1 else 0) := funext (fun i => (pair i).2)
  rw [hb,ha]

private theorem grouped_range {α : Type} (f : Nat → α) (n : Nat) :
    (List.range n).flatMap (fun j => [f (2*j),f (2*j+1)]) = (List.range (2*n)).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih,show 2*(n+1) = 2*n+1+1 by omega,List.range_succ,List.range_succ]
    simp [List.append_assoc]

private theorem round_groups {n} (x : Fin n→Nat) (hx : ∀i,x i<radix) (k count : Nat) (hk : k<128) :
    round (copies n 1) (pack x) k ((List.range count).map (group x (k+1))) =
      (List.range (2*count)).map (group x k) := by
  unfold round
  rw [List.flatMap_map]
  simpa only [Function.comp_def,fork_group x hx k _ hk] using grouped_range (group x k) count

theorem classes_pack {n} (x : Fin n → Nat) (hx : ∀ i, x i < 16) :
    classes (ops n).one (pack x) =
    (List.range 16).map (fun j => pack (fun i => if x i=j then 1 else 0)) := by
  have hR (i) : x i < radix := (hx i).trans (by decide)
  have first : [copies n 1] = (List.range 1).map (group x (3+1)) := by
    simp [group,copies, Nat.div_eq_of_lt (hx _)]
  unfold classes
  rw [ops_one]
  change round _ _ 0 (round _ _ 1 (round _ _ 2 (round _ _ 3 [copies n 1]))) = _
  rw [first, round_groups x hR 3 1 (by decide),round_groups x hR 2 2 (by decide),
    round_groups x hR 1 4 (by decide),round_groups x hR 0 8 (by decide)]
  simp [group]

private theorem zip_sums {n} (xs : List Nat) (f : Nat → Fin n → Nat) (g : Nat → Nat) :
    ((xs.map (fun j => pack (f j))).zipWith (·*·) (xs.map g)).sum =
    pack (fun i => (xs.map (fun j => f j i * g j)).sum) := by
  induction xs with
  | nil => simp;exact (pack_zero n).symm
  | cons x xs ih =>
    simp only [List.map_cons,List.zipWith_cons_cons,List.sum_cons,ih]
    rw [Nat.mul_comm (pack (f x)) (g x),←pack_scale,←pack_add]
    congr 1;funext i;rw [Nat.mul_comm (g x) (f x i)]

attribute [local irreducible] pack coefficientTuple

theorem select_coefficients {n} (x : Fin n→Nat) (hx : ∀ i, x i<16) :
    ((classes (ops n).one (pack x)).zipWith (·*·) coeffs).sum =
      pack (fun i => coefficientTuple (x i)) := by
  rw [classes_pack x hx,coeffs_eq,zip_sums]
  apply congrArg pack;funext i
  have H : ∀ j : Fin 16, ((List.range 16).map (fun k => (if j.val=k then 1 else 0)*coefficientTuple k)).sum =
      coefficientTuple j.val := by decide +kernel
  exact H ⟨x i,hx i⟩

end PN4.CrossLeaf.Full



