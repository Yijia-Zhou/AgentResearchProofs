import PN4.CrossLeafSigned

namespace PN4.CrossLeaf.Full
set_option maxRecDepth 2000

def biasPack {n} (b : Int) (f : Fin n → Int) : Nat :=
  pack (fun i => (b+f i).toNat)

private theorem constant_poly (n : Nat) (b : Int) :
    poly (fun _ : Fin n => b) = b*((ops n).one:Int) := by
  rw [ops_one,copies,cast_pack]
  simpa only [mul_one,Int.natCast_one] using poly_scale (n:=n) b (fun _ => (1:Int))

theorem biasPack_eq {n} (b : Int) (f : Fin n → Int) (h : ∀ i,0 ≤ b+f i) :
    (b*((ops n).one:Int)+poly f).toNat = biasPack b f := by
  rw [←constant_poly,←poly_add,poly_toNat _ h]
  rfl

theorem unbiasPack_eq {n} (b : Nat) (f : Fin n → Int) (h : ∀ i,0 ≤ b+f i) :
    (biasPack b f : Int) - ((b*(ops n).one : Nat):Int) = poly f := by
  unfold biasPack
  rw [cast_pack]
  simp only [Int.toNat_of_nonneg (h _),poly_add,constant_poly,Int.natCast_mul,add_sub_cancel_left]

theorem amplitude_word {n} (f : Fin n → Int) (h : ∀ i, |f i| < 2^50) :
    shiftTrunc (ops n).one (2^50*((ops n).one:Int)+poly f).toNat 19 50 =
    biasPack (2^31) (fun i => (f i).tdiv 524288) := by
  have hn i := (abs_lt.mp (h i)).1
  have hp i := (abs_lt.mp (h i)).2
  rw [biasPack_eq _ f (fun i => by have := hn i;omega),biasPack]
  rw [amplitudeTrunc_pack _ (fun i => by have := hp i;norm_num at *;omega)]
  congr 1;funext i
  rw [Int.toNat_of_nonneg (by have := hn i;omega),add_sub_cancel_left]
  rfl

theorem direction_word {n} (f : Fin n → Int) (h : ∀ i, |f i| < 2^62) :
    shiftTrunc (ops n).one (2^62*((ops n).one:Int)+poly f).toNat 30 62 =
    biasPack (2^32) (fun i => (f i).tdiv 1073741824) := by
  have hn i := (abs_lt.mp (h i)).1
  have hp i := (abs_lt.mp (h i)).2
  rw [biasPack_eq _ f (fun i => by have := hn i;omega),biasPack]
  rw [directionTrunc_pack _ (fun i => by have := hp i;norm_num at *;omega)]
  congr 1;funext i
  rw [Int.toNat_of_nonneg (by have := hn i;omega),add_sub_cancel_left]
  rfl

theorem fromBias_magnitude {n} (f : Fin n → Int) (hf : ∀ i, |f i| ≤ 301989888) :
    absolute (ops n) (sub (ops n) (biasPack (2^31) f) (2^31*(ops n).one)) =
    pack (fun i => (f i).natAbs) := by
  have h₂ i := (abs_le.mp (hf i)).2
  have h₁ i := (abs_le.mp (hf i)).1
  rw [biasPack,ops_one,←copies_eq,copies,sub_pack]
  · rw [absolute_pack _ (fun _ => Nat.mod_lt _ (by decide : 0 < modulus))]
    apply congrArg (@pack n);funext i
    rw [absCell]
    have := h₁ i;have := h₂ i
    have ha := Int.natCast_natAbs (f i)
    by_cases h : 0≤f i
    · rw [abs_of_nonneg h] at ha
      norm_num [modulus] at *;split <;> omega
    · rw [abs_of_neg (by omega)] at ha
      norm_num [modulus] at *;split <;> omega
  · intro i;have := h₂ i;norm_num [modulus];omega
  · exact fun _ => by decide

def cellEnergy (a b : Int) : Nat := (a.natAbs*a.natAbs + b.natAbs*b.natAbs)/2^25

theorem magnitude_energy {n} (a b : Fin n → Int)
    (ha : ∀ i, |a i| ≤ 301989888) (hb : ∀ i, |b i| ≤ 301989888) :
    ((square (ops n) (pack (fun i => (a i).natAbs)) 30 +
      square (ops n) (pack (fun i => (b i).natAbs)) 30) >>> 25) &&& ((2^40-1)*(ops n).one) =
      pack (fun i => cellEnergy (a i) (b i)) := by
  have aa (i) : (a i).natAbs ≤ 301989888 := by exact_mod_cast (Int.natCast_natAbs (a i) ▸ ha i)
  have bb (i) : (b i).natAbs ≤ 301989888 := by exact_mod_cast (Int.natCast_natAbs (b i) ▸ hb i)
  have ss (i) : (a i).natAbs*(a i).natAbs + (b i).natAbs*(b i).natAbs <
      2^64 := (add_le_add (Nat.mul_le_mul (aa i) (aa i)) (Nat.mul_le_mul (bb i) (bb i))).trans_lt (by decide)
  unfold square
  rw [rawMul_packed _ _ (fun i => (aa i).trans_lt (by decide)) 30 (by decide)
        (fun i => (aa i).trans_lt (by decide)),
      rawMul_packed _ _ (fun i => (bb i).trans_lt (by decide)) 30 (by decide)
        (fun i => (bb i).trans_lt (by decide)),
      ←pack_add,rightShift_pack _ (fun i => (ss i).trans (by decide)) 25 40 (by decide)]
  congr 1;funext i
  rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt]
  · rfl
  · have := ss i;norm_num at *;omega

end PN4.CrossLeaf.Full
