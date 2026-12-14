import PN4.CrossModelNormalize

namespace PN4.CrossLeaf.Full

def fieldCell (x k bits : Nat) : Nat := (x >>> k)%2^bits
def tagCell (m : Nat) : Nat := fieldCell m 14 4
def coeffCell (j k : Nat) : Nat := fieldCell (coefficientTuple j) (32*k) 32
def qCell (h z : Nat) : Nat := fieldCell (z*h) 18 32

def hornerCell (m e : Nat) : Nat :=
  let j := tagCell m
  let h := m%2^14
  let r₂ := coeffCell j 2-qCell h (coeffCell j 3)
  let r₁ := coeffCell j 1-qCell h r₂
  fieldCell (e*2977044472-(coeffCell j 0+qCell h r₁+2048)) 12 24

def scalarModel (i : Nat) : Nat :=
  let v := normalizedCell i
  hornerCell v.1 v.2

private theorem coeffBounds : ∀ j : Fin 16, coefficientTuple j.val < radix ∧
    2^28 ≤ coeffCell j.val 1 ∧ 2^28 ≤ coeffCell j.val 2 := by decide +kernel

private theorem coeffSmall (j k : Nat) : coeffCell j k < 2^32 := Nat.mod_lt _ (by decide)

private theorem qSmall {h z : Nat} (hh : h<2^14) (hz : z<2^32) : qCell h z < 2^28 := by
  have hp : z*h < (2^32:Nat)*2^14 := lt_of_le_of_lt (Nat.mul_le_mul_left z hh.le) (Nat.mul_lt_mul_of_pos_right hz (by decide))
  unfold qCell fieldCell
  rw [Nat.shiftRight_eq_div_pow]
  norm_num only [Nat.reducePow] at hp ⊢
  omega

private theorem qPacked {n} (h z : Fin n→Nat) (hh : ∀ i,h i<2^14) (hz : ∀ i,z i<2^32) :
    ((rawMul (pack z) (planes (ops n).one (pack h) 14 0)) >>> 18) &&& ((2^32-1)*(ops n).one) =
      pack (fun i => qCell (h i) (z i)) := by
  have hp (i) : z i*h i < radix := by
    have H := Nat.mul_le_mul (hz i).le (hh i).le
    exact H.trans_lt (by decide)
  rw [rawMul_packed z h (fun i=>(hz i).trans (by decide)) 14 (by decide) hh,rightShift_pack _ hp 18 32 (by decide)]
  rfl

private theorem positivePart {n} (a b : Fin n→Nat) (ha : ∀i,a i<modulus) (hb : ∀i,b i<modulus) :
    sub (ops n) (pack a) (pack b) &&& spread (ge (ops n) (pack a) (pack b)) =
      pack (fun i => a i-b i) := by
  rw [sub_pack a b ha hb,ge_pack a b ha hb,flags_choice]
  · congr 1;funext i
    have a' := ha i; have b' := hb i
    split <;> norm_num [modulus] at * <;> omega
  · intro i;exact Nat.mod_lt _ (by decide)
  · intro i;split <;> decide

set_option maxRecDepth 2048
attribute [local irreducible] pack coefficientTuple

private theorem horner_pack {n} (m e : Fin n→Nat) (hm : ∀i,m i<2^19) (he : ∀i,e i≤31) :
    (let p := ops n
     let j := (pack m >>> 14) &&& (15*p.one)
     let cs := ((classes p.one j).zipWith (·*·) coeffs).sum
     let mask := (2^32-1)*p.one
     let coeff (k : Nat) := (cs >>> (32*k)) &&& mask
     let h := pack m &&& ((2^14-1)*p.one)
     let q (z : Nat) := ((rawMul z (planes p.one h 14 0)) >>> 18) &&& mask
     let r2 := coeff 2-q (coeff 3)
     let r1 := coeff 1-q r2
     let lhs := pack e*2977044472
     let rhs := coeff 0+q r1+2048*p.one
     ((sub p lhs rhs &&& spread (ge p lhs rhs)) >>> 12) &&& ((2^24-1)*p.one)) =
      pack (fun i => hornerCell (m i) (e i)) := by
  let j := fun i => tagCell (m i)
  let h := fun i => m i % 2^14
  let C := fun k i => coeffCell (j i) k
  let R₂ := fun i => C 2 i-qCell (h i) (C 3 i)
  let R₁ := fun i => C 1 i-qCell (h i) (R₂ i)
  let a := fun i => 2977044472*e i
  let b := fun i => C 0 i+qCell (h i) (R₁ i)+2048
  have hj (i) : j i < 16 := Nat.mod_lt _ (by decide)
  have hh (i) : h i < 2^14 := Nat.mod_lt _ (by decide)
  have cSmall (k i) : C k i<2^32 := coeffSmall _ _
  have hc₂ (i) := (coeffBounds ⟨j i,hj i⟩).2.2
  have hc₁ (i) := (coeffBounds ⟨j i,hj i⟩).2.1
  have hr₂ (i) : R₂ i < 2^32 := (Nat.sub_le _ _).trans_lt (cSmall 2 i)
  have hr₁ (i) : R₁ i < 2^32 := (Nat.sub_le _ _).trans_lt (cSmall 1 i)
  have ha (i) : a i<modulus := by have hi := he i;dsimp [a,modulus];omega
  have hb (i) : b i<modulus := by have ht := qSmall (hh i) (hr₁ i);have hc := cSmall 0 i;dsimp [b,modulus];omega
  have hc (k : Nat) (hk : k≤3) :
      ((pack (fun i => coefficientTuple (j i))) >>> (32*k)) &&& ((2^32-1)*(ops n).one) = pack (C k) := by
    exact rightShift_pack _ (fun i => (coeffBounds ⟨j i,hj i⟩).1) (32*k) 32 (by omega)
  have ej : ((pack m >>> 14) &&& (15*(ops n).one)) = pack j :=
    rightShift_pack _ (fun i=>(hm i).trans (by decide)) 14 4 (by decide)
  have e₂ : pack (C 2) - pack (fun i => qCell (h i) (C 3 i)) = pack R₂ :=
    (pack_sub _ _ (fun i => (qSmall (hh i) (cSmall 3 i)).le.trans (hc₂ i))).symm
  have e₁ : pack (C 1) - pack (fun i => qCell (h i) (R₂ i)) = pack R₁ :=
    (pack_sub _ _ (fun i => (qSmall (hh i) (hr₂ i)).le.trans (hc₁ i))).symm
  have ea : pack e*2977044472 = pack a := by rw [Nat.mul_comm,←pack_scale]
  have eb : pack (C 0)+pack (fun i => qCell (h i) (R₁ i))+2048*(ops n).one = pack b := by
    rw [ops_one,←copies_eq,copies,←pack_add,←pack_add]
  dsimp only
  rw [ej,select_coefficients j hj,hc 0 (by decide),hc 1 (by decide),hc 2 (by decide),hc 3 (by decide),
      mask_pack _ (fun i=>(hm i).trans (by decide)) 14 (by decide),
      qPacked h (C 3) hh (cSmall 3),e₂,qPacked h R₂ hh hr₂,e₁,qPacked h R₁ hh hr₁,ea,eb,
      positivePart a b ha hb,rightShift_pack _ (fun i => (Nat.sub_le _ _).trans_lt ((ha i).trans (by decide))) 12 24 (by decide)]
  apply congrArg (fun z : Fin n → Nat => pack z);funext i
  change ((2977044472*e i-b i) >>> 12) % 2^24 = _
  rw [Nat.mul_comm 2977044472 (e i)] <;> rfl

theorem modelWeight_pack {n} (x : Fin n → Nat) (hx : ∀ i, x i < 2^19) :
    modelWeight (ops n) (pack x) = pack (fun i => scalarModel (x i)) := by
  unfold modelWeight
  rw [normalize_pack x hx]
  exact horner_pack _ _ (fun i => (normalizedCell_bounds _ (hx i)).1)
    (fun i => (normalizedCell_bounds _ (hx i)).2)

theorem scalarModel_bound (x : Nat) : scalarModel x < 2^24 := Nat.mod_lt _ (by decide)

#print axioms modelWeight_pack
end PN4.CrossLeaf.Full





