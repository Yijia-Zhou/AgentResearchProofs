import PN4.CrossLeafCore
import Mathlib.Tactic

/-! Cross-leaf integer arithmetic for 128-bit slots, as in tools/cross_leaf_bench.py.
Bits 0..95 hold a residue modulo 2^96. The gap above each residue makes the
Horner sum fit in a slot before the mask is reapplied. -/
namespace PN4.CrossLeaf

theorem pack_add {n} (f g : Fin n → Nat) :
    pack (fun j => f j+g j) = pack f+pack g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack,ih]; ring

theorem pack_scale {n} (a : Nat) (f : Fin n → Nat) :
    pack (fun j => a*f j) = a*pack f := by
  induction n with
  | zero => simp [pack]
  | succ n ih => simp only [pack,ih]; ring

theorem pack_zero (n : Nat) : copies n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => change 0+radix*copies n 0=0; simp [ih]

theorem slot_pack {n} (f : Fin n → Nat) (h : ∀ j, f j < radix) (j : Nat) :
    slot (pack f) j = if hj : j<n then f ⟨j,hj⟩ else 0 := by
  have div_slot (x k : Nat) : slot x k = x / radix^k % radix := by
    rw [slot,Nat.shiftRight_eq_div_pow,pow_mul]
  simp only [div_slot]
  induction n generalizing j with
  | zero => simp [pack]
  | succ n ih =>
    cases j with
    | zero => simp [pack,Nat.add_mod,Nat.mod_eq_of_lt (h 0)]
    | succ j =>
      rw [pack,pow_succ',←Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < radix),Nat.div_eq_of_lt (h 0),Nat.zero_add]
      rw [ih (fun k => f k.succ) (fun k => h k.succ)]
      split <;> split <;> first | rfl | omega

theorem slots_ext {x y : Nat} (h : ∀ j, slot x j = slot y j) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  have e := congrArg (fun v => v.testBit (k%128)) (h (k/128))
  simpa only [slot,radix,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    decide_eq_true (Nat.mod_lt k (by decide : 0<128)),Bool.true_and,Nat.div_add_mod] using e

theorem slot_and (x y j : Nat) : slot (x &&& y) j = slot x j &&& slot y j := by
  simp only [slot,radix,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem pack_and {n} (f g : Fin n → Nat) (hf : ∀ i, f i < radix) (hg : ∀ i, g i < radix) :
    pack f &&& pack g = pack (fun i => f i &&& g i) := by
  apply slots_ext
  intro j
  rw [slot_and,slot_pack f hf,slot_pack g hg,slot_pack _ (fun i => Nat.and_le_left.trans_lt (hf i))]
  by_cases h : j < n <;> simp [h]

private theorem narrow_shift (x j k t : Nat) (ht : k+t ≤ 128) :
    slot (x >>> k) j % 2^t = ((slot x j) >>> k) % 2^t := by
  apply Nat.eq_of_testBit_eq
  intro a
  by_cases ha : a<t
  · have ha' : a<128 := by omega
    have hka : k+a<128 := by omega
    simp only [slot,radix,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      decide_eq_true ha,decide_eq_true ha',decide_eq_true hka,Bool.true_and]
    congr 1
    omega
  · simp only [Nat.testBit_mod_two_pow,decide_eq_false ha,Bool.false_and]

private theorem bit_in_slot (x j k : Nat) (hk : k < 128) :
    slot (x >>> k) j % 2 = (slot x j >>> k) % 2 :=
  narrow_shift x j k 1 (by omega)

theorem flags_pack {n} (y : Fin n → Nat) (hy : ∀ i, y i < radix) (k : Nat) (hk : k < 128) :
    flags n (pack y) k = pack (fun i => (y i >>> k) % 2) := by
  apply slots_ext
  intro j
  have hb i : (y i >>> k) % 2 < radix := (Nat.mod_lt _ (by decide : 0<2)).trans (by decide)
  rw [flags,copies,slot_and,slot_pack _ (fun _ => by decide),slot_pack _ hb]
  by_cases h : j < n
  · simp only [dif_pos h]
    rw [show (1:Nat) = 2^1-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    change slot (pack y >>> k) j % 2 = (y ⟨j,h⟩ >>> k)%2
    rw [bit_in_slot _ _ _ hk,slot_pack _ hy,dif_pos h]
  · simp [h]

theorem spread_pack {n} (c : Fin n → Nat) :
    spread (pack c) = pack (fun i => (modulus-1)*c i) := by
  rw [spread,Nat.shiftLeft_eq,pack_scale]
  change pack c * 79228162514264337593543950336 - pack c =
    79228162514264337593543950335 * pack c
  omega

theorem step_pack {n} (acc x f : Fin n → Nat)
    (ha : ∀ i, acc i < modulus) (hx : ∀ i, x i < modulus) (hf : ∀ i, f i ≤ 1) :
    step n (pack acc) (pack x) (pack f) = pack (fun i => (2*acc i+x i*f i)%modulus) := by
  have narrow : modulus ≤ radix := by decide
  have hx' i := (hx i).trans_le narrow
  have hmask i : (modulus-1)*f i < radix := by
    have h := hf i
    change (79228162514264337593543950335:Nat)*f i < 340282366920938463463374607431768211456
    omega
  have select (i : Fin n) : x i &&& ((modulus-1)*f i) = x i*f i := by
    have h : f i = 0 ∨ f i = 1 := by have := hf i; omega
    rcases h with h|h
    · simp [h]
    · rw [h,Nat.mul_one,Nat.mul_one]
      change x i &&& (2^96-1) = x i
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (hx i)]
  have hsum (i : Fin n) : 2*acc i+x i*f i < radix := by
    have h0 := ha i; have h1 := hx i; have h2 := Nat.mul_le_mul_left (x i) (hf i)
    norm_num [radix,modulus] at *; omega
  rw [step,spread_pack,pack_and x _ hx' hmask]
  simp_rw [select]
  rw [Nat.shiftLeft_eq,show (pack acc)*2^1 = 2*pack acc by ring,← pack_scale,← pack_add,
    copies,pack_and _ _ hsum (fun _ => by decide)]
  congr 1
  funext i
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem product_pack {n} (x y : Fin n → Nat) (hx : ∀ i, x i < modulus) (hy : ∀ i, y i < radix)
    (bits start : Nat) (hbound : start+bits ≤ 128) :
    product n (pack x) (pack y) bits start =
      pack (fun i => (x i*((y i >>> start)%2^bits))%modulus) := by
  induction bits generalizing start with
  | zero => simp only [product,pow_zero,Nat.mod_one,Nat.mul_zero,Nat.zero_mod]
            exact (pack_zero n).symm
  | succ k ih =>
    have hs : start < 128 := by omega
    rw [product, ih (start+1) (by omega), flags_pack y hy start hs]
    rw [step_pack _ _ _ (fun _ => Nat.mod_lt _ (by decide)) hx
      (fun i => by have h := Nat.mod_lt (y i >>> start) (by decide : 0<2); omega)]
    congr 1
    funext i
    have hshift : y i >>> (start+1) = (y i >>> start)/2 := by
      rw [Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ 1]
    rw [hshift,pow_succ',Nat.mod_mul]
    let hi := (y i >>> start)/2%2^k
    let lo := (y i >>> start)%2
    change (2*((x i*hi)%modulus)+x i*lo)%modulus = (x i*(lo+2*hi))%modulus
    rw [show x i*(lo+2*hi) = 2*(x i*hi)+x i*lo by ring]
    rw [Nat.add_mod,Nat.mul_mod_mod,←Nat.add_mod]

theorem slot_product {n} (x y : Fin n → Nat) (hx : ∀ i, x i < modulus)
    (bits : Nat) (hk : bits ≤ 128) (hy : ∀ i, y i < 2^bits) (i : Fin n) :
    slot (product n (pack x) (pack y) bits 0) i.val = (x i*y i)%modulus := by
  have hrad : 2^bits ≤ radix := Nat.pow_le_pow_right (by decide) hk
  rw [product_pack x y hx (fun j => (hy j).trans_le hrad) bits 0 (by omega),
    slot_pack _ (fun j => (Nat.mod_lt _ (by decide : 0<modulus)).trans (by decide)),dif_pos i.isLt]
  simp [Nat.mod_eq_of_lt (hy i)]

theorem fromPlanes_eq (n x y k start : Nat) :
    fromPlanes (copies n (modulus-1)) x (planes (copies n 1) y k start) =
    product n x y k start := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih => simp only [product,planes,fromPlanes,step,flags,ih]

end PN4.CrossLeaf

