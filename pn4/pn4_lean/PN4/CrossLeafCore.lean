import Std

namespace PN4.CrossLeaf

abbrev radix : Nat := 2^128
abbrev modulus : Nat := 2^96

def pack : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + radix * pack (fun i : Fin n => f i.succ)

def slot (x j : Nat) := (x >>> (128*j)) % radix
def copies (n v : Nat) := pack (fun _ : Fin n => v)
def flags (n p bit : Nat) := (p >>> bit) &&& copies n 1
def spread (p : Nat) := (p <<< 96)-p
def step (n acc x plane : Nat) :=
  ((acc <<< 1)+(x &&& spread plane)) &&& copies n (modulus-1)
def product (n x y : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, start => step n (product n x y k (start+1)) x (flags n y start)

def planes (unit w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, start => spread ((w >>> start) &&& unit) :: planes unit w k (start+1)

def fromPlanes (mask x : Nat) : List Nat → Nat
  | [] => 0
  | p::tail => ((fromPlanes mask x tail <<< 1)+(x &&& p)) &&& mask

end PN4.CrossLeaf
