import PN4.CrossLeafOps

namespace PN4.CrossLeaf.Full

private theorem xor_ones (x : Nat) (hx : x < modulus) : x ^^^ (modulus-1) = modulus-1-x := by
  have e := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat 96 x))
  simpa only [BitVec.toNat_xor,BitVec.toNat_allOnes,BitVec.toNat_not,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx] using e

/-- Magnitude of a 96-bit two's-complement lane. -/
def absCell (x : Nat) := if x<2^95 then x else modulus-x

theorem absolute_pack {n} (f : Fin n → Nat) (hf : ∀ i, f i<modulus) :
    absolute (ops n) (pack f) = pack (fun i => absCell (f i)) := by
  let bit i := (f i >>> 95)%2
  let inv i := (modulus-1)*bit i
  have hbit i : bit i≤1 := by dsimp [bit];have := Nat.mod_lt (f i >>> 95) (by decide : 0<2);omega
  have hinv i : inv i<modulus := by
    dsimp [inv];have := hbit i;change 79228162514264337593543950335*_ < 79228162514264337593543950336
    omega
  have hxor : pack f ^^^ pack inv = pack (fun i => f i ^^^ inv i) := by
    apply slots_ext;intro j
    rw [show slot (pack f ^^^ pack inv) j = slot (pack f) j ^^^ slot (pack inv) j by
      simp only [slot,radix,Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]]
    rw [slot_pack _ (fun i => (hf i).trans (by decide)),slot_pack _ (fun i => (hinv i).trans (by decide)),
      slot_pack _ (fun i => (Nat.xor_lt_two_pow (hf i) (hinv i)).trans (by decide : modulus<radix))]
    by_cases hj : j<n <;> simp [hj]
  have select (i) : (f i ^^^ inv i)+bit i = absCell (f i) := by
    have h := hf i
    by_cases hp : f i<2^95
    · have hb : bit i=0 := by dsimp [bit];rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt hp]
      rw [absCell,if_pos hp];simp [inv,hb]
    · have hb : bit i=1 := by
        dsimp [bit];rw [Nat.shiftRight_eq_div_pow];norm_num [modulus] at h hp ⊢;omega
      rw [show inv i=modulus-1 by simp [inv,hb],xor_ones (f i) h,hb,absCell,if_neg hp]
      omega
  have ha (i) : absCell (f i) < modulus := by
    have h := hf i;dsimp [absCell];split <;> norm_num [modulus] at * <;> omega
  rw [absolute,sign_pack f (fun i => (hf i).trans (by decide))]
  change ((pack f ^^^ spread (pack bit))+pack bit) &&& (ops n).mask = _
  rw [spread_pack,hxor,←pack_add,ops_mask,copies_eq,←ops_one]
  simp_rw [select]
  rw [mask_pack _ (fun j => (ha j).trans (by decide)) 96 (by decide)]
  congr 1;funext i;exact Nat.mod_eq_of_lt (ha i)

private theorem shiftTrunc_fields {n} (f : Fin n → Nat) (hf : ∀ i,f i<radix)
    (k b : Nat) (hk : k≤b) (hb : b≤95) :
    shiftTrunc (ops n).one (pack f) k b =
      pack (fun i => ((f i >>> k)%2^(b+1-k)) +
        (1-((f i >>> b)%2))*((((f i%2^k)+(2^k-1)) >>> k)%2)) := by
  let r (i : Fin n) := f i%2^k
  let v (i : Fin n) := r i+(2^k-1)
  have hr (i) : r i<2^k := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hp : 2^k≤2^95 := Nat.pow_le_pow_right (by decide) (by omega)
  have hv (i) : v i<radix := by
    dsimp [v];have h := hr i
    norm_num [radix] at *;omega
  let q i := (f i >>> k)%2^(b+1-k)
  let s i := (f i >>> b)%2
  let t i := (v i >>> k)%2
  have hs (i) : s i≤1 := by dsimp [s];have := Nat.mod_lt (f i >>> b) (by decide : 0<2);omega
  have ht (i) : t i≤1 := by dsimp [t];have := Nat.mod_lt (v i >>> k) (by decide : 0<2);omega
  have hneg : (ops n).one - pack s = pack (fun i => 1-s i) := by
    rw [ops_one];exact (pack_sub (fun _ => 1) s hs).symm
  have hrule : (pack f >>> b) &&& (ops n).one = pack s := by
    rw [show (ops n).one = (2^1-1)*(ops n).one by simp, rightShift_pack f hf b 1 (by omega)]
    rfl
  have hvbit : (pack v >>> k) &&& (ops n).one = pack t := by
    rw [show (ops n).one = (2^1-1)*(ops n).one by simp,rightShift_pack v hv k 1 (by omega)]
    rfl
  have hlow : (pack f &&& ((2^k-1)*(ops n).one)) + (2^k-1)*(ops n).one = pack v := by
    rw [mask_pack f hf k (by omega),ops_one,←copies_eq,copies,←pack_add]
  have hsel : pack (fun i => 1-s i) &&& pack t = pack (fun i => (1-s i)*t i) := by
    rw [pack_and _ _ (fun i => lt_of_le_of_lt (Nat.sub_le 1 _) (by decide))
      (fun i => (ht i).trans_lt (by decide))]
    congr 1;funext i
    have h1 : 1-s i = 0 ∨ 1-s i = 1 := by omega
    have h2 : t i = 0 ∨ t i = 1 := by have := ht i;omega
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> simp [h1,h2]
  unfold shiftTrunc
  dsimp only
  rw [rightShift_pack f hf k (b+1-k) (by omega),hrule,hneg,hlow,hvbit,hsel,←pack_add]

private theorem amp_cell (x : Nat) (hx : x<2^51) :
    (((x >>> 19)%2^32 + (1-((x >>> 50)%2))*(((x%2^19+(2^19-1)) >>> 19)%2) : Nat):Int) =
      2^31+((x:Int)-2^50).tdiv (2^19) := by
  simp only [Nat.shiftRight_eq_div_pow,Int.tdiv_eq_ediv,Int.dvd_iff_emod_eq_zero]
  norm_num only [show Int.sign ((2:Int)^19) = 1 by decide,Nat.reducePow,Int.reducePow] at *
  simp only [show Int.sign (524288:Int)=1 by decide]
  by_cases h₁ : x<1125899906842624
  · have hq : 1-x/1125899906842624%2 = 1 := by omega
    rw [hq,one_mul];split <;> omega
  · have hq : 1-x/1125899906842624%2 = 0 := by omega
    rw [hq,zero_mul];split <;> omega

private theorem dir_cell (x : Nat) (hx : x<2^63) :
    (((x >>> 30)%2^33 + (1-((x >>> 62)%2))*(((x%2^30+(2^30-1)) >>> 30)%2) : Nat):Int) =
      2^32+((x:Int)-2^62).tdiv (2^30) := by
  simp only [Nat.shiftRight_eq_div_pow,Int.tdiv_eq_ediv,Int.dvd_iff_emod_eq_zero]
  norm_num only [show Int.sign ((2:Int)^30) = 1 by decide,Nat.reducePow,Int.reducePow] at *
  simp only [show Int.sign (1073741824:Int)=1 by decide]
  by_cases h₁ : x<4611686018427387904
  · have hq : 1-x/4611686018427387904%2 = 1 := by omega
    rw [hq,one_mul];split <;> omega
  · have hq : 1-x/4611686018427387904%2 = 0 := by omega
    rw [hq,zero_mul];split <;> omega

theorem amplitudeTrunc_pack {n} (f : Fin n → Nat) (hf : ∀ i,f i<2^51) :
    shiftTrunc (ops n).one (pack f) 19 50 =
      pack (fun i => (2^31+((f i:Int)-2^50).tdiv 524288).toNat) := by
  rw [shiftTrunc_fields _ (fun i => (hf i).trans (by decide)) _ _ (by decide) (by decide)]
  congr 1;funext i;exact congrArg Int.toNat (amp_cell (f i) (hf i))

theorem directionTrunc_pack {n} (f : Fin n → Nat) (hf : ∀ i,f i<2^63) :
    shiftTrunc (ops n).one (pack f) 30 62 =
      pack (fun i => (2^32+((f i:Int)-2^62).tdiv 1073741824).toNat) := by
  rw [shiftTrunc_fields _ (fun i => (hf i).trans (by decide)) _ _ (by decide) (by decide)]
  congr 1;funext i;exact congrArg Int.toNat (dir_cell (f i) (hf i))

end PN4.CrossLeaf.Full
