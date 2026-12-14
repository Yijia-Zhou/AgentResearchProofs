import PN4.CrossLeafGeomSound

namespace PN4.CrossLeaf.Full
set_option maxHeartbeats 600000
attribute [local irreducible] pack word96 res96

def errNat (w : Nat) := 16384*(4*w+1048576)
def dBias (w : Nat) (d : Int) := ((w:Int)*4294967296+d).toNat
def penaltyNat (m : Int) (h w : Nat) (d : Int) := ((exactG m d).natAbs+errNat w)*h

theorem errNat_cast (w : Nat) : (errNat w : Int) = exactErr w := by simp [errNat,exactErr]
theorem dBias_cast {w : Nat} {d : Int} (hd : |d| ≤ 2^30*(w:Int)) :
    (dBias w d : Int) = (w:Int)*4294967296+d := by
  unfold dBias
  apply Int.toNat_of_nonneg
  rw [abs_le] at hd
  norm_num at hd
  omega

theorem dBias_lt {w : Nat} {d : Int} (hw : w < 2^29) (hd : |d| ≤ 2^30*(w:Int)) :
    dBias w d < modulus := by
  have hs := dBias_cast hd
  rw [abs_le] at hd
  norm_num [modulus] at *
  omega

private theorem bounded_mask {n} (f : Fin n → Nat) (hf : ∀ i,f i < modulus) :
    pack f &&& (ops n).mask = pack f := by
  rw [mask_eq,mask_pack _ (fun i => (hf i).trans (by decide)) _ (by decide)]
  simp only [Nat.mod_eq_of_lt (hf _)]

theorem packed_energy {n} (w e : Fin n → Nat) (hw : ∀ i,w i<2^29) (he : ∀ i,e i<2^61) :
    sub (ops n) (pack e) (14*pack w) = word96 (fun i => (e i:Int)-14*w i) := by
  rw [←pack_scale,direct_word e (fun i => (he i).trans (by decide)),
    direct_word (fun j => 14*w j) (fun j => by have := hw j;norm_num [modulus] at *;omega),word96_sub]
  congr 1

theorem packed_err {n} (w : Fin n → Nat) :
    (4*pack w+1048576*(ops n).one) <<< 14 = pack (fun i => errNat (w i)) := by
  rw [ops_one,←copies_eq,copies,←pack_scale,←pack_add,Nat.shiftLeft_eq,
    Nat.mul_comm (pack _),←pack_scale]
  rfl

theorem packed_dir {n} (w : Fin n → Nat) (d : Fin n → Int)
    (hw : ∀ i,w i<2^29) (hd : ∀ i,|d i|≤2^30*(w i:Int)) :
    sub (ops n) (pack (fun i => dBias (w i) (d i))) (pack w <<< 32) = word96 d := by
  rw [Nat.shiftLeft_eq,Nat.mul_comm (pack w),←pack_scale,
    direct_word _ (fun i => dBias_lt (hw i) (hd i)),direct_word (fun i => 2^32*w i)
      (fun i => by have := hw i;norm_num [modulus] at *;omega),word96_sub]
  congr 1;funext i
  rw [dBias_cast (hd i)]
  push_cast
  ring

theorem packed_grad {n} (w : Fin n → Nat) (m d : Fin n → Int)
    (hw : ∀ i,w i<2^29) (hd : ∀ i,|d i|≤2^30*(w i:Int)) :
    sub (ops n) (shl (ops n)
      (sub (ops n) (pack (fun i => dBias (w i) (d i))) (pack w <<< 32)) 14)
      (shl (ops n) ((238453079*word96 m) &&& (ops n).mask) 20) =
      word96 (fun i => exactG (m i) (d i)) := by
  rw [packed_dir w d hw hd,word96_shl _ _ (by decide),word96_scale _ (by decide),
    word96_shl _ _ (by decide),word96_sub]
  congr 1;funext i;unfold exactG;ring

private theorem penaltyNat_le {m d : Int} {h w : Nat} (hm : |m| ≤ 16384) (hh : h≤16384)
    (hw : w<2^29) (hd : |d|≤2^30*(w:Int)) :
    penaltyNat m h w d ≤ (2^74+2^46)*16384 := by
  have hw' : (w:Int) ≤ 2^29 := by exact_mod_cast hw.le
  have hg := gradient_limit hm hw' hd
  have hg' : (exactG m d).natAbs ≤ 2^74 := by exact_mod_cast (show ((exactG m d).natAbs:Int) ≤ 2^74 by simpa using hg)
  have he : errNat w ≤ 2^46 := by unfold errNat;norm_num at *;omega
  exact Nat.mul_le_mul (Nat.add_le_add hg' he) hh

private theorem packed_pen_term {n} (m d : Fin n → Int) (h w : Fin n → Nat)
    (hm : ∀ i, |m i|≤16384) (hh : ∀ i,h i≤16384) (hw : ∀ i,w i<2^29)
    (hd : ∀ i,|d i|≤2^30*(w i:Int)) :
    (rawMul (absolute (ops n) (word96 fun i => exactG (m i) (d i))+pack (fun i => errNat (w i)))
      (planes (ops n).one (pack h) 15 0)) &&& (ops n).mask =
      pack (fun i => penaltyNat (m i) (h i) (w i) (d i)) := by
  have gbound i := gradient_limit (hm i) (by exact_mod_cast (hw i).le : (w i:Int)≤2^29) (hd i)
  rw [word96_abs _ (fun i => (gbound i).trans_lt (by decide)),←pack_add,rawMul_packed]
  · exact bounded_mask _ (fun i => (penaltyNat_le (hm i) (hh i) (hw i) (hd i)).trans_lt (by decide))
  · intro i
    have hg : (exactG (m i) (d i)).natAbs ≤ 2^74 := by
      exact_mod_cast (show ((exactG (m i) (d i)).natAbs:Int) ≤ 2^74 by simpa using gbound i)
    have hw' := hw i
    unfold errNat
    norm_num [modulus] at *;omega
  · decide
  · exact fun i => (hh i).trans_lt (by decide)

def packedPenalty (p : Ops) (ms hs : List Nat) (w err : Nat) (ds : List Nat) : Nat :=
  ((ds.zip ms).zipWith (fun (d,z) h =>
    let g := sub p (shl p (sub p d (w <<< 32)) 14) (shl p ((238453079*z) &&& p.mask) 20)
    rawMul (absolute p g+err) (planes p.one h 15 0) &&& p.mask) hs).sum &&& p.mask

theorem packed_penalty {n} (m d : Fin n → Fin 8 → Int) (h : Fin n → Fin 8 → Nat) (w : Fin n → Nat)
    (hm : ∀ i j, |m i j|≤16384) (hh : ∀ i j,h i j≤16384) (hw : ∀ i,w i<2^29)
    (hd : ∀ i j,|d i j|≤2^30*(w i:Int)) :
    packedPenalty (ops n) (List.ofFn fun j => word96 fun i => m i j)
      (List.ofFn fun j => pack fun i => h i j) (pack w) (pack fun i => errNat (w i))
      (List.ofFn fun j => pack fun i => dBias (w i) (d i j)) =
    pack (fun i => ∑ j,penaltyNat (m i j) (h i j) (w i) (d i j)) := by
  simp only [packedPenalty,List.zip_eq_zipWith,zipWithFn,packed_grad _ _ _ hw (hd · _),
    packed_pen_term _ _ _ _ (hm · _) (hh · _) hw (hd · _),sum_packed]
  apply bounded_mask
  intro i
  have H : (∑ j, penaltyNat (m i j) (h i j) (w i) (d i j)) ≤ ∑ _j : Fin 8, (2^74+2^46)*16384 :=
    Finset.sum_le_sum fun j _ => penaltyNat_le (hm i j) (hh i j) (hw i) (hd i j)
  norm_num [modulus] at H ⊢
  omega

theorem penaltyNat_cast (m d : Fin 8 → Int) (h : Fin 8 → Nat) (w : Nat) :
    (↑(∑ j, penaltyNat (m j) (h j) w (d j)) : Int) = exactPenalty m (fun j => h j) d w := by
  simp [penaltyNat,exactPenalty,errNat_cast]
end PN4.CrossLeaf.Full
