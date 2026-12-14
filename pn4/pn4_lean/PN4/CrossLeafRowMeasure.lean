import PN4.CrossLeafReading
import PN4.CrossLeafDot
import PN4.CrossLeafGridCore

namespace PN4.CrossLeaf.Full
open PN4.Certificate
set_option maxHeartbeats 100000
attribute [local irreducible] pack ops sourceRow scalarAmp scalarEnergy atMid

def ampWord (p : Ops) (m : List Int) (r : Row) (sel : Int × Int → Int) : Nat :=
  shiftTrunc p.one (2^50*(p.one:Int)+dot m r sel).toNat 19 50

def energyWord (p : Ops) (a b : Nat) : Nat :=
  let z x := absolute p (sub p x (2^31*p.one))
  ((square p (z a) 30+square p (z b) 30) >>> 25) &&& ((2^40-1)*p.one)

def directionWord (p : Ops) (a b : Nat) (c : Int × Int) : Nat :=
  let bias : Nat := 2^31*p.one
  let d := (2^62*(p.one:Int)+c.1*((a:Int)-(bias:Int))+c.2*((b:Int)-(bias:Int))).toNat
  shiftTrunc p.one d 30 62

def signedRowMids (n : Nat) (mids : List Nat) : List Int :=
  (16384*((ops n).one:Int)) :: mids.map (fun x : Nat => (x:Int)-16384*((ops n).one:Int))

theorem ampWords_exact (n : Nat) (mids : List Nat) (hlen : mids.length=8)
    (canonical : ∀ j : Fin 8, pack (fun i : Fin n => slot (mids.getD j.val 0) i.val) =
      mids.getD j.val 0) (hm : ∀ (i : Fin n) j, |atMid mids i j| ≤ J) (k : Fin 30) :
    ampWord (ops n) (signedRowMids n mids) (sourceRow k) Prod.fst =
      biasPack (2^31) (fun i : Fin n => (scalarAmp (atMid mids i) k).1) ∧
    ampWord (ops n) (signedRowMids n mids) (sourceRow k) Prod.snd =
      biasPack (2^31) (fun i : Fin n => (scalarAmp (atMid mids i) k).2) := by
  simp only [ampWord,signedRowMids,packed_source_dot n mids hlen canonical,scalarAmp_from_dot]
  exact ⟨amplitude_word _ (fun i => (source_dot_bounds (hm i) k).1),
         amplitude_word _ (fun i => (source_dot_bounds (hm i) k).2)⟩

theorem cellEnergy_scalar (m : Fin 8 → Int) (k : Fin 30) :
    ((cellEnergy (scalarAmp m k).1 (scalarAmp m k).2 : Nat):Int) = scalarEnergy m k := by
  simp only [cellEnergy,scalarEnergy,PN4.Certificate.sq,Int.natCast_ediv,Int.natCast_add,Int.natCast_mul,
    Int.natCast_natAbs,←abs_mul,abs_mul_self]
  rfl

theorem energyWords_exact {n} (m : Fin n → Fin 8 → Int) (hm : ∀ i j, |m i j| ≤ J)
    (k : Fin 30) :
    energyWord (ops n) (biasPack (2^31) fun i => (scalarAmp (m i) k).1)
      (biasPack (2^31) fun i => (scalarAmp (m i) k).2) =
    pack (fun i => (scalarEnergy (m i) k).toNat) := by
  unfold energyWord
  dsimp only
  rw [fromBias_magnitude _ (fun i => (scalarAmp_bounds (hm i) k).1),
      fromBias_magnitude _ (fun i => (scalarAmp_bounds (hm i) k).2),
      magnitude_energy _ _ (fun i => (scalarAmp_bounds (hm i) k).1)
        (fun i => (scalarAmp_bounds (hm i) k).2)]
  apply congrArg (@pack n);funext i
  exact congrArg Int.toNat (cellEnergy_scalar (m i) k)

theorem dirWords_exact {n} (m : Fin n → Fin 8 → Int) (hm : ∀ i j, |m i j| ≤ J)
    (k : Fin 30) (j : Fin 8) :
    directionWord (ops n) (biasPack (2^31) fun i => (scalarAmp (m i) k).1)
      (biasPack (2^31) fun i => (scalarAmp (m i) k).2)
      ((sourceRow k).tail.getD j.val (0,0)) =
    biasPack (2^32) (fun i => scalarDir (m i) k j) := by
  have ha (i) := (abs_le.mp (scalarAmp_bounds (hm i) k).1).1
  have hb (i) := (abs_le.mp (scalarAmp_bounds (hm i) k).2).1
  unfold directionWord
  dsimp only
  have ar := unbiasPack_eq (2^31) (fun i => (scalarAmp (m i) k).1) (fun i => by have := ha i;norm_num;omega)
  have ai := unbiasPack_eq (2^31) (fun i => (scalarAmp (m i) k).2) (fun i => by have := hb i;norm_num;omega)
  simp only [Int.natCast_pow,show ((2:Nat):Int)=2 by rfl,Int.natCast_mul] at ar ai ⊢
  rw [ar,ai]
  rw [←poly_scale,←poly_scale,add_assoc,←poly_add,direction_word _ (fun i => direction_raw_bound (hm i) k j)]
  apply congrArg (biasPack (n:=n) (2^32));funext i;exact scalarDir_get _ _ _

def energyNat (m : Fin 8 → Int) (k : Fin 30) : Nat := (scalarEnergy m k).toNat
def indexCell (m : Fin 8 → Int) (N : Nat) (k : Fin 30) : Nat := indexNat (energyNat m k) N

theorem scalarEnergy_zero_le (m : Fin 8 → Int) (k : Fin 30) : 0 ≤ scalarEnergy m k :=
  cellEnergy_scalar m k ▸ Int.natCast_nonneg _

theorem energyNat_bound (m : Fin 8 → Int) (hm : ∀ j,|m j|≤J) (k : Fin 30) :
    energyNat m k < radix := by
  obtain ⟨ha,hb⟩ := scalarAmp_bounds hm k
  have ta : (scalarAmp m k).1.natAbs ≤ 301989888 := by exact_mod_cast (Int.natCast_natAbs (scalarAmp m k).1 ▸ ha)
  have tb : (scalarAmp m k).2.natAbs ≤ 301989888 := by exact_mod_cast (Int.natCast_natAbs (scalarAmp m k).2 ▸ hb)
  rw [energyNat,←cellEnergy_scalar]
  unfold cellEnergy
  exact (Nat.div_le_self ..).trans_lt ((add_le_add (Nat.mul_le_mul ta ta) (Nat.mul_le_mul tb tb)).trans_lt (by decide))

end PN4.CrossLeaf.Full
