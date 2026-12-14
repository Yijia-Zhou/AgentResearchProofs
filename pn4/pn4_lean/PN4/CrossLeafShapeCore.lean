import PN4.CrossLeafFull
import PN4.EqualityPacked

namespace PN4.CrossLeaf.Full
open PN4.Certificate

/-- An unbiased midpoint in the 1/16384 tick coordinates of Certificate.Box. -/
def atMid (mids : List Nat) (i : Nat) (j : Fin 8) : Int :=
  Int.ofNat (slot (mids.getD j.val 0) i) - 16384

def atWidth (widths : List Nat) (i : Nat) (j : Fin 8) : Int :=
  Int.ofNat (slot (widths.getD j.val 0) i)

/-- The whole closed rectangle represented by lane i, including both endpoints. -/
def atBox (n : Nat) (mids widths : List Nat) (i : Fin n) : Box :=
  List.ofFn fun j : Fin 8 =>
    (atMid mids i.val j-atWidth widths i.val j, atMid mids i.val j+atWidth widths i.val j)

def midColumns {n : Nat} (boxes : Fin n → Box) : List Nat :=
  List.ofFn fun j : Fin 8 => pack (fun i => (StrictFast.mid (boxes i) j+16384).toNat)

def widthColumns {n : Nat} (boxes : Fin n → Box) : List Nat :=
  List.ofFn fun j : Fin 8 => pack (fun i => (StrictFast.width (boxes i) j).toNat)

def rowIndex (k : Fin 30) : StrictFast.Index :=
  (Fin.cases none some (Fin.ofNat 6 (k.val/5)), Fin.ofNat 5 k.val)

def sourceRow (k : Fin 30) : Row := Samples.rows.getD k.val []

/-- Scalar summaries which can be projected out of the cross-leaf accumulators. -/
def scalarAmp (m : Fin 8 → Int) (k : Fin 30) := amplitude (sourceRow k) (List.ofFn m)
def scalarEnergy (m : Fin 8 → Int) (k : Fin 30) :=
  let a := scalarAmp m k
  (sq a.1+sq a.2)/T

def scalarIndex (m : Fin 8 → Int) (n : Int) (k : Fin 30) :=
  min K (max 1 (up ((scalarEnergy m k+14)*8*K) n))

def scalarDir (m : Fin 8 → Int) (k : Fin 30) (j : Fin 8) :=
  let a := scalarAmp m k
  let c := (sourceRow k).getD j.succ.val (0,0)
  (c.1*a.1+c.2*a.2).tdiv A

end PN4.CrossLeaf.Full

