import PN4.EqualityPacked

namespace PN4.Key

abbrev base := 65536

def digit (key word : Nat) : Nat := (key >>> (16*word)) % base

/-- The result changes exactly one 16-bit digit. -/
def put (key word old value : Nat) : Nat := key ^^^ ((old ^^^ value) <<< (16*word))

/-- Lower and upper children of the same closed axis split. -/
def children (key axis : Nat) : Nat × Nat :=
  let word := 2*axis
  let lo := digit key word
  let hi := digit key (word+1)
  let middle := (lo+hi) >>> 1
  (put key (word+1) hi middle, put key word lo middle)

def child (key axis : Nat) (right : Bool) :=
  let pair := children key axis
  if right then pair.2 else pair.1

def endpoint (key j : Nat) : Int × Int :=
  ((digit key (2*j):Int)-16384, (digit key (2*j+1):Int)-16384)

def Good (k : Nat) := ∀ i : Fin 16, digit k i.val ≤ 32768

end PN4.Key
