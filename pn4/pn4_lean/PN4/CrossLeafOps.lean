import PN4.CrossLeafDigits
import PN4.CrossLeafFull

namespace PN4.CrossLeaf

/-- Positional polynomial with signed coefficients, before adding enough bias
to make every digit nonnegative. No bounds are required for linearity. -/
def poly : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0+(radix:Int)*poly (fun i : Fin n => f i.succ)

theorem cast_pack {n} (f : Fin n → Nat) : (pack f : Int) = poly (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack,poly,ih]

theorem poly_add {n} (f g : Fin n → Int) :
    poly (fun i => f i+g i) = poly f+poly g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [poly,ih];ring

theorem poly_sub {n} (f g : Fin n → Int) :
    poly (fun i => f i-g i) = poly f-poly g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [poly,ih];ring

theorem poly_scale {n} (v : Int) (f : Fin n → Int) :
    poly (fun i => v*f i) = v*poly f := by
  induction n with
  | zero => simp [poly]
  | succ n ih => simp only [poly,ih];ring

theorem poly_toNat {n} (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    (poly f).toNat = pack (fun i => (f i).toNat) := by
  have hc := cast_pack (fun i => (f i).toNat)
  simp only [Int.toNat_of_nonneg (hf _)] at hc
  exact congrArg Int.toNat hc.symm

theorem pack_sub {n} (f g : Fin n → Nat) (hle : ∀ i, g i ≤ f i) :
    pack (fun i => f i-g i) = pack f - pack g := by
  have he : pack (fun i => f i-g i) + pack g = pack f := by
    rw [←pack_add];congr 1;funext i
    exact Nat.sub_add_cancel (hle i)
  omega

theorem copies_eq (n v : Nat) : copies n v = v*copies n 1 := by
  rw [copies,copies,←pack_scale]
  simp

theorem flags_choice {n} (x take : Fin n → Nat) (hx : ∀ i,x i<modulus) (ht : ∀ i,take i≤1) :
    pack x &&& spread (pack take) = pack (fun i => x i*take i) := by
  rw [spread_pack,pack_and]
  · congr 1;funext i
    rcases (show take i=0 ∨ take i=1 by have := ht i;omega) with h|h
    · simp [h]
    · rw [h,Nat.mul_one,Nat.mul_one]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 96).trans (Nat.mod_eq_of_lt (hx i))
  · exact fun i => (hx i).trans (by decide)
  · intro i
    have := ht i
    change 79228162514264337593543950335*take i < 340282366920938463463374607431768211456
    omega

namespace Full

theorem ops_one (n : Nat) : (ops n).one = copies n 1 := by
  have h : copies n 1*(radix-1)+1 = radix^n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (1+radix*copies n 1)*(radix-1)+1 = radix^(n+1)
      rw [pow_succ,←ih]
      norm_num [radix] <;> ring
  change ((1 <<< (128*n))-1)/(radix-1) = _
  rw [Nat.shiftLeft_eq,Nat.one_mul,pow_mul,← h,Nat.add_sub_cancel,
    Nat.mul_div_cancel _ (by decide : 0 < radix-1)]

theorem ops_mask (n : Nat) : (ops n).mask = copies n (modulus-1) := by
  rw [copies_eq n (modulus-1),←ops_one]
  rfl

theorem ops_guard (n : Nat) : (ops n).guardWord = copies n modulus := by
  rw [copies_eq n modulus,←ops_one]
  rfl

theorem mask_pack {n} (f : Fin n → Nat) (hf : ∀ i,f i<radix) (k : Nat) (hk : k≤128) :
    pack f &&& ((2^k-1)*(ops n).one) = pack (fun i => f i%2^k) := by
  rw [ops_one,←copies_eq,copies,pack_and f _ hf]
  · congr 1;funext i;exact Nat.and_two_pow_sub_one_eq_mod .. 
  · intro i
    have : 2^k ≤ radix := Nat.pow_le_pow_right (by decide) hk
    have := Nat.two_pow_pos k
    omega

/-- A checked guard bit makes packed subtraction agree with subtraction modulo 2^96. -/
theorem sub_pack {n} (f g : Fin n → Nat) (hf : ∀ i,f i<modulus) (hg : ∀ i,g i<modulus) :
    sub (ops n) (pack f) (pack g) = pack (fun i => (modulus+f i-g i)%modulus) := by
  have hle (i : Fin n) : g i ≤ modulus+f i := by have := hg i;omega
  have hb (i : Fin n) : modulus+f i-g i < radix := by
    have H := hf i
    norm_num [modulus,radix] at H ⊢;omega
  rw [sub,ops_guard,ops_mask,copies,←pack_add,←pack_sub _ _ hle,copies,pack_and _ _ hb (fun _ => by decide)]
  congr 1;funext i;exact Nat.and_two_pow_sub_one_eq_mod _ 96

private theorem right_shift_field {n} (f : Fin n → Nat) (hf : ∀ i,f i<radix)
    (k bits : Nat) (hk : k+bits≤128) :
    (pack f >>> k) &&& ((2^bits-1)*(ops n).one) = pack (fun i => (f i >>> k)%2^bits) := by
  have narrow (x j) : slot (x >>> k) j % 2^bits = (slot x j >>> k)%2^bits := by
    apply Nat.eq_of_testBit_eq;intro a
    by_cases h : a<bits
    · have h1 : a<128 := by omega
      have h2 : k+a<128 := by omega
      simp only [slot,radix,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true h,
        decide_eq_true h1,decide_eq_true h2,Bool.true_and]
      congr 1;omega
    · simp only [Nat.testBit_mod_two_pow, decide_eq_false h,Bool.false_and]
  have hp : 2^bits≤radix := Nat.pow_le_pow_right (by decide) (by omega)
  have hmask : ∀ _ : Fin n,2^bits-1 < radix := by intro _;have := Nat.two_pow_pos bits;omega
  have hout : ∀ i, (f i >>> k)%2^bits < radix := fun i => (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le hp
  rw [ops_one, ←copies_eq]
  apply slots_ext;intro j
  rw [slot_and,copies,slot_pack _ hmask,slot_pack _ hout]
  by_cases hj : j<n
  · simp only [dif_pos hj]
    rw [Nat.and_two_pow_sub_one_eq_mod,narrow,slot_pack _ hf,dif_pos hj]
  · simp [hj]

theorem ge_pack {n} (f g : Fin n → Nat) (hf : ∀ i,f i<modulus) (hg : ∀ i,g i<modulus) :
    ge (ops n) (pack f) (pack g) = pack (fun i => if g i≤f i then 1 else 0) := by
  have hle (i : Fin n) : g i ≤ modulus+f i := by have := hg i;omega
  have hb (i : Fin n) : modulus+f i-g i < radix := by
    have H := hf i;norm_num [modulus,radix] at H ⊢;omega
  rw [ge,ops_guard,copies,←pack_add,←pack_sub _ _ hle]
  rw [show (ops n).one = (2^1-1)*(ops n).one by simp, right_shift_field _ hb 96 1 (by decide)]
  congr 1;funext i
  rw [Nat.shiftRight_eq_div_pow]
  have h0 := hf i; have h1 := hg i
  norm_num [modulus] at h0 h1 ⊢
  split <;> omega

theorem shl_pack {n} (f : Fin n → Nat) (hf : ∀ i,f i<radix) (k : Nat) (hk : k≤96) :
    shl (ops n) (pack f) k = pack (fun i => (f i%2^(96-k))*2^k) := by
  rw [shl,mask_pack _ hf _ (by omega),Nat.shiftLeft_eq,mul_comm,←pack_scale]
  congr 1;funext i;exact Nat.mul_comm .. 

theorem sign_pack {n} (f : Fin n → Nat) (hf : ∀ i,f i<radix) :
    sign (ops n) (pack f) = pack (fun i => (f i >>> 95)%2) := by
  rw [sign,show (ops n).one = (2^1-1)*(ops n).one by simp,right_shift_field _ hf 95 1 (by decide)]
  rfl

theorem rawMul_pack {n} (f g : Fin n → Nat) (hf : ∀ i,f i<modulus)
    (hg : ∀ i,g i<radix) (k start : Nat) (hk : start+k≤128) :
    rawMul (pack f) (planes (ops n).one (pack g) k start) =
      pack (fun i => f i*((g i >>> start)%2^k)) := by
  induction k generalizing start with
  | zero => simp only [planes,rawMul,pow_zero,Nat.mod_one,Nat.mul_zero];exact (pack_zero n).symm
  | succ k ih =>
    rw [planes,rawMul,ih (start+1) (by omega),ops_one]
    change _+(pack f &&& spread (flags n (pack g) start)) = _
    rw [flags_pack _ hg _ (by omega),flags_choice _ _ hf
      (fun i => by have := Nat.mod_lt (g i >>> start) (by decide : 0<2);omega)]
    rw [Nat.shiftLeft_eq,show ∀ a : Nat,a*2^1=2*a by intro a;ring,←pack_scale,←pack_add]
    congr 1;funext i
    have hgsh : g i >>> (start+1) = (g i >>> start)/2 := by rw [Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ 1]
    rw [hgsh,show (2:Nat)^(k+1)=2*2^k by rw [pow_succ'],Nat.mod_mul]
    ring

theorem rawMul_packed {n} (f g : Fin n → Nat) (hf : ∀ i,f i<modulus)
    (k : Nat) (hk : k≤128) (hg : ∀ i,g i<2^k) :
    rawMul (pack f) (planes (ops n).one (pack g) k 0) = pack (fun i => f i*g i) := by
  rw [rawMul_pack _ _ hf (fun i => (hg i).trans_le (Nat.pow_le_pow_right (by decide) hk)) k 0 (by omega)]
  congr 1;funext i;simp [Nat.mod_eq_of_lt (hg i)]

theorem fits_pack {n} (f : Fin n → Nat) (hf : ∀ i,f i<radix) (k : Nat) (hk : k≤128) :
    fits (ops n) (pack f) k = true ↔ ∀ i,f i<2^k := by
  simp only [fits,beq_iff_eq,mask_pack f hf k hk]
  constructor
  · intro h i
    have e := congrArg (fun z => slot z i.val) h
    have hp : 2^k≤radix := Nat.pow_le_pow_right (by decide) hk
    simp only [slot_pack _ (fun j => (Nat.mod_lt (f j) (Nat.two_pow_pos k)).trans_le hp),
      slot_pack _ hf,dite_true,dif_pos i.isLt] at e
    exact e ▸ Nat.mod_lt _ (Nat.two_pow_pos k)
  · intro h;congr 1;funext i;exact Nat.mod_eq_of_lt (h i)

/-- Accepted bit-width guards also exclude stray data beyond the final slot. -/
theorem canonical_of_fits {n x k : Nat} (hk : k≤128) (h : fits (ops n) x k = true) :
    pack (fun i : Fin n => slot x i.val) = x := by
  have H : x &&& ((2^k-1)*(ops n).one) = x := by simpa only [fits,beq_iff_eq] using h
  rw [ops_one,←copies_eq,copies] at H
  have hb (j) : slot x j<radix := Nat.mod_lt _ (by decide)
  have hp : 2^k ≤ radix := Nat.pow_le_pow_right (by decide) hk
  have hh : ∀ _ : Fin n, 2^k-1<radix := by intro i;have := Nat.two_pow_pos k;omega
  apply slots_ext;intro j
  rw [slot_pack _ (fun i => hb i.val)]
  by_cases hj : j<n
  · simp [hj]
  · have e := congrArg (fun z => slot z j) H
    rw [slot_and,slot_pack _ hh] at e
    simpa [hj] using e

theorem rightShift_pack {n} (f : Fin n → Nat) (hf : ∀ i,f i<radix) (k bits : Nat) (hk : k+bits≤128) :
    (pack f >>> k) &&& ((2^bits-1)*(ops n).one) = pack (fun i => (f i >>> k)%2^bits) :=
  right_shift_field f hf k bits hk

end Full
end PN4.CrossLeaf
