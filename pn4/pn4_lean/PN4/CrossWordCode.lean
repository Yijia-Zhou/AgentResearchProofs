import PN4.CrossLeafFull

namespace PN4.CrossLeaf.WordCode
open Full

/-- Unsigned 96-bit straight-line arithmetic. Register zero is the most recent
result. The single input is the initial register. -/
inductive Instr where
  | lit (c : Nat)
  | add (x y : Nat)
  | sub (x y : Nat)
  | ge (x y : Nat)
  | scale (c x : Nat)
  | band (x y : Nat)
  | field (lo width x : Nat)
  | mul (bits x y : Nat)

structure Algebra where
  lit : Nat → Nat
  add : Nat → Nat → Nat
  sub : Nat → Nat → Nat
  ge : Nat → Nat → Nat
  scale : Nat → Nat → Nat
  band : Nat → Nat → Nat
  field : Nat → Nat → Nat → Nat
  mul : Nat → Nat → Nat → Nat

def eval (a : Algebra) (r : Nat → Nat) : Instr → Nat
  | .lit c => a.lit c
  | .add x y => a.add (r x) (r y)
  | .sub x y => a.sub (r x) (r y)
  | .ge x y => a.ge (r x) (r y)
  | .scale c x => a.scale c (r x)
  | .band x y => a.band (r x) (r y)
  | .field lo w x => a.field lo w (r x)
  | .mul k x y => a.mul k (r x) (r y)

def run (a : Algebra) : List Instr → List Nat → Nat
  | [], rs => rs.getD 0 0
  | i::tail, rs => run a tail (eval a (fun k => rs.getD k 0) i :: rs)

def scalar : Algebra where
  lit c := c%modulus
  add x y := (x+y)%modulus
  sub x y := (modulus+x-y)%modulus
  ge x y := if y≤x then 1 else 0
  scale c x := ((c%2^32)*x)%modulus
  band x y := x &&& y
  field lo w x := (x >>> (min lo 96)) % 2^(min w (96-min lo 96))
  mul k x y := (x*(y%2^(min k 32)))%modulus

def packed (p : Ops) : Algebra where
  lit c := (c%modulus)*p.one
  add x y := (x+y) &&& p.mask
  sub := Full.sub p
  ge := Full.ge p
  scale c x := ((c%2^32)*x) &&& p.mask
  band x y := x &&& y
  field lo w x := (x >>> (min lo 96)) &&& ((2^(min w (96-min lo 96))-1)*p.one)
  mul k x y := (rawMul x (planes p.one y (min k 32) 0)) &&& p.mask

end PN4.CrossLeaf.WordCode
