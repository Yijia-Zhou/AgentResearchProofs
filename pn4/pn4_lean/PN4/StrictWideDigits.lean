import PN4.StrictWideCore
import Mathlib.Tactic

namespace PN4.StrictWide

/-- Little-endian positional integer polynomial; coefficients may be signed. -/
def poly : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + radix * poly (fun i : Fin n => f i.succ)

def word : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + radix * word (fun i : Fin n => f i.succ)

theorem word_cast {n} (f : Fin n → Nat) : ((word f : Nat):Int) = poly (fun j => (f j : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [word,poly,ih]

theorem poly_add {n} (f g : Fin n → Int) :
    poly (fun j => f j+g j) = poly f+poly g := by
  induction n with
  | zero => simp [poly]
  | succ n ih => simp only [poly,ih]; ring

theorem poly_mul {n} (a : Int) (f : Fin n → Int) :
    poly (fun j => a*f j) = a*poly f := by
  induction n with
  | zero => simp [poly]
  | succ n ih => simp only [poly,ih]; ring

theorem word_add {n} (f g : Fin n → Nat) :
    word (fun j => f j + g j) = word f + word g := by
  induction n with
  | zero => simp [word]
  | succ n ih => simp only [word,ih]; ring

theorem word_mul {n} (a : Nat) (f : Fin n → Nat) :
    word (fun j => a*f j) = a*word f := by
  induction n with
  | zero => simp [word]
  | succ n ih => simp only [word,ih]; ring

def limb (p j : Nat) : Nat := (p >>> (64*j)) % (2^64)

theorem limb_div (p j : Nat) : limb p j = p / radix^j % radix := by
  rw [limb,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem limb_word {n} (f : Fin n → Nat) (h : ∀ j, f j < radix) (k : Nat) :
    limb (word f) k = if hk : k < n then f ⟨k,hk⟩ else 0 := by
  rw [limb_div]
  induction n generalizing k with
  | zero => simp [word]
  | succ n ih =>
    cases k with
    | zero => simp [word,Nat.add_mod,Nat.mod_eq_of_lt (h 0)]
    | succ k =>
      rw [word,pow_succ', ←Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < radix),Nat.div_eq_of_lt (h 0),Nat.zero_add]
      rw [ih (fun j => f j.succ) (fun j => h j.succ)]
      split <;> split <;> first | rfl | omega

theorem word_ext {p q : Nat} (h : ∀ j, limb p j = limb q j) : p=q := by
  apply Nat.eq_of_testBit_eq
  intro k
  have e := congrArg (fun v => v.testBit (k%64)) (h (k/64))
  have hk : k%64 < 64 := Nat.mod_lt _ (by decide)
  simpa only [limb,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true hk,
    Bool.true_and, Nat.div_add_mod] using e

theorem limb_and (p q j : Nat) :
    limb (p &&& q) j = limb p j &&& limb q j := by
  simp only [limb,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

private theorem narrow_shift (x j k t : Nat) (ht : k+t ≤ 64) :
    (limb (x >>> k) j) % 2^t = ((limb x j) >>> k) % 2^t := by
  apply Nat.eq_of_testBit_eq
  intro a
  by_cases ha : a<t
  · have ha' : a<64 := by omega
    have hka : k+a<64 := by omega
    simp only [limb,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true ha,decide_eq_true ha',decide_eq_true hka,Bool.true_and]; congr 1; omega
  · simp [Nat.testBit_mod_two_pow,ha]

/-- Extract uniform length-t bit fields at offset k in every lane without
    interference from its neighbour, including the lane at the high end. -/
theorem masked_shift {n} (f : Fin n → Nat) (h : ∀ i, f i < radix) (k t : Nat) (ht : k+t≤64) :
    ((word f >>> k) &&& word (fun _ : Fin n => 2^t-1)) =
    word (fun i => (f i >>> k) % 2^t) := by
  have hpow : 2^t ≤ radix := by
    change 2^t ≤ 2^64
    apply Nat.pow_le_pow_right (by decide); omega
  have hmask : ∀ _ : Fin n, 2^t-1 < radix := by intro _; have := Nat.two_pow_pos t; omega
  have hout : ∀ i, ((f i >>> k)%2^t) < radix :=
    fun i => (Nat.mod_lt _ (Nat.two_pow_pos t)).trans_le hpow
  apply word_ext
  intro j
  rw [limb_and,limb_word _ hmask,limb_word _ hout]
  by_cases hj : j<n
  · simp only [dif_pos hj]
    rw [Nat.and_two_pow_sub_one_eq_mod,narrow_shift _ _ _ _ ht,limb_word _ h,dif_pos hj]
  · simp [hj]

private theorem and_flags (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    a &&& b = a*b := by interval_cases a <;> interval_cases b <;> decide

private theorem trunc_limb (x : Nat) (hx : x < 2^63) :
    (((x >>> 30)%2^34 +
      (1 - ((x >>> 62)%2)) * (((x%2^30 + (2^30-1)) >>> 30)%2) : Nat):Int) =
        2^32 + ((x:Int) -2^62).tdiv (2^30) := by
  simp only [Nat.shiftRight_eq_div_pow]
  simp only [Int.tdiv_eq_ediv, Int.dvd_iff_emod_eq_zero]
  norm_num only [show Int.sign ((2:Int)^30) = 1 by decide, Nat.reducePow,Int.reducePow] at *
  simp only [show Int.sign (1073741824:Int) = 1 by decide]
  by_cases h₁ : x < 4611686018427387904
  · have hq : 1 - x / 4611686018427387904 % 2 = 1 := by omega
    rw [hq,one_mul];split <;> omega
  · have hq : 1 - x / 4611686018427387904 % 2 = 0 := by omega
    rw [hq,zero_mul];split <;> omega

theorem directionQuotients_word (f : Fin 8 → Nat) (h : ∀ i, f i < 2^63) :
    directionQuotients (word f) =
      word (fun i => (2^32 + (((f i:Int)-2^62).tdiv (2^30)) : Int).toNat) := by
  have hr : ∀ i, f i < radix := fun i => (h i).trans (by decide)
  let a := fun i => (f i >>> 30)%2^34
  let s := fun i => (f i >>> 62)%2
  let r := fun i => f i % 2^30
  let u := fun i => r i + (2^30-1)
  let v := fun i => (u i >>> 30)%2
  have rep : word (fun _ : Fin 8 => 1) = unit8 := by decide +kernel
  have repv (t : Nat) : (2^t-1)*unit8 = word (fun _ : Fin 8 => 2^t-1) := by
    rw [←rep,←word_mul]; simp
  have hul : ∀ i, u i < radix := by
    intro i; dsimp [u,r]; have := Nat.mod_lt (f i) (by decide : 0<2^30)
    norm_num [radix] at *; omega
  have hsub : unit8-word s = word (fun i => 1-s i) := by
    have H : word (fun i => 1-s i) + word s = unit8 := by
      rw [←word_add, ←rep];congr 1;funext i
      have := Nat.mod_lt (f i >>> 62) (by decide : 0<2);dsimp [s];omega
    omega
  have hflags : word (fun i => 1-s i) &&& word v = word (fun i => (1-s i)*v i) := by
    apply word_ext; intro j
    have hs (i) : s i ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have hv (i) : v i ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have h₁ (i) : 1-s i < radix := by dsimp [radix];omega
    have h₂ (i) : v i < radix := (hv i).trans_lt (by decide)
    have h₃ (i) : (1-s i)*v i < radix := by nlinarith [hs i,hv i,Nat.sub_le 1 (s i), show 1<radix by decide]
    rw [limb_and,limb_word _ h₁,limb_word _ h₂,limb_word _ h₃]
    split <;> simp_all [and_flags]
  unfold directionQuotients
  dsimp only
  rw [repv 34, masked_shift f hr 30 34 (by decide)]
  have hsg : ((word f >>> 62) &&& unit8) = word s := by
    simpa [s, rep] using masked_shift f hr 62 1 (by decide)
  rw [hsg]
  change word a + ((unit8-word s) &&& _) = _
  rw [hsub,repv 30]
  have hlo : word f &&& word (fun _ : Fin 8 => 2^30-1) = word r := by
    simpa [r] using masked_shift f hr 0 30 (by decide)
  rw [hlo,←word_add]
  change word a + (word (fun i => 1-s i) &&& ((word u >>> 30) &&& unit8)) = _
  rw [show unit8=word (fun _ : Fin 8 => 2^1-1) by decide +kernel, masked_shift u hul 30 1 (by decide)]
  change word a + (word (fun i => 1-s i) &&& word v) = _
  rw [hflags,←word_add]
  congr 1;funext i
  have e := congrArg Int.toNat (trunc_limb (f i) (h i))
  simpa only [Int.toNat_natCast] using e

end PN4.StrictWide



