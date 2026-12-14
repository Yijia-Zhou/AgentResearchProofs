import PN4.KeyCore
import PN4.CrossLeafFull

namespace PN4.Key
open CrossLeaf CrossLeaf.Full

def pair (lo hi : Nat) := lo+(hi <<< 16)

def words (c : Nat → Nat) (start count : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ go s => c s + (go (s+1) <<< 32)) count start

theorem words_zero (c : Nat → Nat) (s : Nat) : words c s 0=0 := rfl
theorem words_succ (c : Nat → Nat) (s n : Nat) :
    words c s (n+1)=c s+(words c (s+1) n <<< 32) := rfl

def coordsOK (p : Ops) (m h : Nat) :=
  fits p m 16 && fits p h 15 && (ge p m h == p.one) && fits p (m+h) 16

def frameOK (n : Nat) (ms hs : List Nat) :=
  (List.range 8).all fun j => coordsOK (ops n) (ms.getD j 0) (hs.getD j 0)

def coordWords (ms hs : List Nat) (j : Nat) :=
  let m := ms.getD j 0
  let h := hs.getD j 0
  pair (m-h) (m+h)

/-- Two packed columns carry all 16 original fields of a lane. -/
def keyList (ms hs : List Nat) (first count : Nat) : List Nat :=
  let col := coordWords ms hs
  let low := words col 0 4
  let high := words col 4 4
  (List.range' first count).map fun i => slot low i + (slot high i <<< 128)

end PN4.Key
