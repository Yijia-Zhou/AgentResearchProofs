import PN4.CrossLeafOps
import PN4.CrossCubic

namespace PN4.CrossLeaf.WordCode
open Full

private theorem short_product {x y : Nat} (hx : x<modulus) (hy : y<2^32) : x*y<radix := by
  exact (Nat.mul_le_mul (Nat.le_pred_of_lt hx) (Nat.le_pred_of_lt hy)).trans_lt (by decide)

private theorem bounded (r : Nat → Nat) (hr : ∀ k, r k < modulus) (i : Instr) :
    eval scalar r i < modulus := by
  cases i with
  | lit | add | sub | scale | mul => exact Nat.mod_lt _ (by decide)
  | ge => simp only [eval,scalar]; split <;> decide
  | band x y => exact (Nat.and_le_left ..).trans_lt (hr x)
  | field lo w x =>
    apply (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
    exact Nat.pow_le_pow_right (by decide) (by omega : min w (96-min lo 96) ≤ 96)

private theorem masked {n : Nat} (f : Fin n → Nat) (hf : ∀ j, f j < radix) :
    pack f &&& (ops n).mask = pack (fun j => f j % modulus) :=
  mask_pack f hf 96 (by decide)

private theorem eval_pack {n : Nat} (rs : Fin n → Nat → Nat)
    (h : ∀ j k, rs j k < modulus) (i : Instr) :
    eval (packed (ops n)) (fun k => pack (fun j => rs j k)) i =
      pack (fun j => eval scalar (rs j) i) := by
  have h128 (j k) : rs j k < radix := (h j k).trans (by decide)
  cases i with
  | lit c =>
    change c % modulus * (ops n).one = copies n (c % modulus)
    rw [ops_one, copies_eq n (c % modulus)]
  | add x y =>
    simp only [eval,packed,scalar,←pack_add]
    exact masked _ (fun j => by have := h j x; have := h j y; unfold modulus radix at *; omega)
  | sub x y => exact sub_pack _ _ (fun j => h j x) (fun j => h j y)
  | ge x y => exact ge_pack _ _ (fun j => h j x) (fun j => h j y)
  | scale c x =>
    simp only [eval,packed,scalar,←pack_scale]
    exact masked _ (fun j => by rw [Nat.mul_comm]; exact short_product (h j x) (Nat.mod_lt _ (by decide)))
  | band x y => exact pack_and _ _ (fun j => h128 j x) (fun j => h128 j y)
  | field lo w x =>
    exact rightShift_pack _ (fun j => h128 j x) _ _ (by omega)
  | mul k x y =>
    simp only [eval,packed,scalar]
    rw [rawMul_pack _ _ (fun j => h j x) (fun j => h128 j y) (min k 32) 0 (by omega)]
    simp only [Nat.shiftRight_zero]
    apply masked
    intro j
    exact short_product (h j x) ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
      (Nat.pow_le_pow_right (by decide) (min_le_right k 32)))

private theorem run_pack {n : Nat} (prog : List Instr) (xs : List Nat) (rs : Fin n → List Nat)
    (link : ∀ k, xs.getD k 0 = pack (fun j => (rs j).getD k 0))
    (small : ∀ j k, (rs j).getD k 0 < modulus) :
    run (packed (ops n)) prog xs = pack (fun j => run scalar prog (rs j)) := by
  induction prog generalizing rs xs with
  | nil => simpa [run,List.getD] using link 0
  | cons i tail ih =>
    have he : eval (packed (ops n)) (fun k => xs.getD k 0) i =
        pack (fun j => eval scalar (fun k => (rs j).getD k 0) i) := by
      rw [show (fun k => xs.getD k 0) = (fun k => pack (fun j => (rs j).getD k 0)) from funext link]
      exact eval_pack _ small i
    refine ih _ (fun j => eval scalar (fun k => (rs j).getD k 0) i :: rs j) ?_ ?_
    · intro k; cases k with
      | zero => exact he
      | succ k => exact link k
    · intro j k; cases k with
      | zero => exact bounded _ (small j) i
      | succ k => exact small j k

private theorem run_small (prog : List Instr) (rs : List Nat)
    (h : ∀ k, rs.getD k 0 < modulus) : run scalar prog rs < modulus := by
  induction prog generalizing rs with
  | nil => exact h 0
  | cons i tail ih =>
    apply ih
    intro k
    cases k with
    | zero => exact bounded _ h i
    | succ k => exact h k

theorem weight_small {i : Nat} (hi : i < modulus) : (weight i).toNat < modulus := by
  change run scalar cubic [i] < modulus
  apply run_small
  intro k
  cases k with
  | zero => exact hi
  | succ k => simp [List.getD]

private theorem final_field24 (pre : List Instr) (rs : List Nat) :
    run scalar (pre ++ [.field 12 24 0]) rs < 2^24 := by
  induction pre generalizing rs with
  | nil =>
    change (rs.getD 0 0 >>> 12) % 2^24 < 2^24
    exact Nat.mod_lt _ (by decide)
  | cons i tail ih => exact ih _

set_option maxRecDepth 4096 in
theorem weight_24 (i : Nat) : (weight i).toNat < 2^24 := by
  have prog : cubic = cubic.dropLast ++ [.field 12 24 0] := by rfl
  change run scalar cubic [i] < 2^24
  rw [prog]
  exact final_field24 _ _

theorem weightWord_pack {n : Nat} (ix : Fin n → Nat) (h : ∀ j, ix j < modulus) :
    weightWord (ops n) (pack ix) = pack (fun j => (weight (ix j)).toNat) := by
  apply run_pack (rs := fun j => [ix j])
  · intro k; cases k with
    | zero => rfl
    | succ k => exact (pack_zero n).symm
  · intro j k; cases k with
    | zero => exact h j
    | succ k => simp [List.getD]

end PN4.CrossLeaf.WordCode
