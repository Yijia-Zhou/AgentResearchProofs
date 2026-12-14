import PN4.StrictWideConstants
import PN4.EqualityGridCore

namespace PN4.StrictWide
open PN4.Certificate

def radix : Nat := 0x10000000000000000
def unit8 : Nat := 0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001
def unit60 : Nat := (2^3840-1) / (2^64-1)
def ampBias : Int := 2^50
def dirBias : Int := 2^62

def amplitudeWord (m : Fin 8 → Int) : Nat :=
  (ampBias * unit60 + J*ampColumn[0]! +
    StrictFast.isum StrictFast.indices8 (fun j => m j * ampColumn[j.val+1]!)).toNat

/-- In each 64-bit field, input equals 2^62 + signed numerator. The output
    field equals 2^32 plus truncation toward zero after dividing by 2^30. -/
def directionQuotients (p : Nat) : Nat :=
  let low := (2^30-1)*unit8
  let q := (p >>> 30) &&& ((2^34-1)*unit8)
  let negative := unit8 - ((p >>> 62) &&& unit8)
  let remNonzero := ((((p &&& low) + low) >>> 30) &&& unit8)
  q + (negative &&& remNonzero)

/-- Fields 0..7 contain biased directional products; field 8 contains a one,
    and fields 9 and above contain the energy. Multiplication by a nonnegative
    weight accumulates all ten quantities simultaneously. -/
def rowTotal (lookup : Nat → Int) (n : Int) (k : Nat) (a : Nat) : Option Nat := do
  let re := (((a % radix : Nat):Int)-ampBias).tdiv 524288
  let im := ((((a >>> 64) % radix : Nat):Int)-ampBias).tdiv 524288
  let s := (re*re+im*im)/T
  let ix := min K (max 1 (up ((s+14)*8*K) n))
  let w := lookup ix.toNat
  guard (0 ≤ w && w < 16777216)
  let (r,i) := dirRow[k]!
  let p := (dirBias * unit8 + re*r + im*i).toNat
  return w.toNat*(directionQuotients p + 2^512 + (s.toNat <<< 576))

def totals (lookup : Nat → Int) (n : Int) : Nat → Nat → Nat → Option Nat
  | 0, _, acc => some acc
  | k+1, a, acc => do
    let r ← rowTotal lookup n (29-k) a
    totals lookup n k (a >>> 128) (acc+r)

def check (lookup : Nat → Int) (b : Box) : Bool := Id.run do
  let m := StrictFast.mid b
  let h := StrictFast.width b
  unless StrictFast.indices8.all (fun j => mag (m j) ≤ 16384 &&
      m j-h j ≤ (b.getD j.val (0,0)).1 && (b.getD j.val (0,0)).2 ≤ m j+h j) do
    return false
  let n := StrictFast.tickNorm m
  let hh := StrictFast.isum StrictFast.indices8 (fun j => (h j)^2)
  let rad := cSqrt hh
  let some data := totals lookup n 30 (amplitudeWord m) 0 | return false
  let sumW : Int := (data >>> 512) % radix
  let sumE : Int := (data >>> 576 : Nat)
  let err := 16384*(4*sumW + 1048576)
  let pen := StrictFast.isum StrictFast.indices8 fun j =>
    let dir := (((data >>> (64*j.val)) % radix : Nat):Int) - sumW*4294967296
    let g := 16384*dir-238453079*m j*1048576
    (mag g+err)*h j
  return 0 ≤ rad && hh ≤ rad^2 &&
    0 < 6*(268435456*(sumE-14*sumW)-238453079*n*1048576-
        2*pen-13*1048576*33554432*hh)-1048576*33554432*16384*rad

end PN4.StrictWide


