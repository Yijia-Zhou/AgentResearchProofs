import PN4.CrossLeafGridCore
import PN4.CertificateSamples

/-! Arithmetic probe. A table witness supplies one packed index and one packed
weight per measurement. This evaluator verifies the indices. The weight-to-log
relation is a separate input obligation for the checker assembled from it. -/
namespace PN4.CrossLeaf.Full
open PN4.Certificate

structure Batch where
  lanes : Nat
  /-- Eight midpoint words, each endpoint-tick midpoint biased by 16384. -/
  mids : List Nat
  widths : List Nat
  radius : Nat
  indices : List Nat
  weights : List Nat

structure Ops where
  one : Nat
  mask : Nat
  guardWord : Nat

def ops (n : Nat) : Ops :=
  let u := ((1 <<< (128*n))-1)/(radix-1)
  ⟨u,(modulus-1)*u,modulus*u⟩

def sub (p : Ops) (x y : Nat) := (p.guardWord+x-y) &&& p.mask
def shl (p : Ops) (x k : Nat) := (x &&& ((2^(96-k)-1)*p.one)) <<< k
def ge (p : Ops) (x y : Nat) := ((p.guardWord+x-y) >>> 96) &&& p.one
def sign (p : Ops) (x : Nat) := (x >>> 95) &&& p.one
def absolute (p : Ops) (x : Nat) :=
  let f := sign p x
  ((x ^^^ spread f)+f) &&& p.mask

/-- Each true product is smaller than 2^128 when y uses at most 32 bits
and x at most 96. Intermediate products are high-bit prefixes of y. -/
def rawMul (x : Nat) : List Nat → Nat
  | [] => 0
  | v::tail => (rawMul x tail <<< 1) + (x &&& v)

def square (p : Ops) (x bits : Nat) := rawMul x (planes p.one x bits 0)

def shiftTrunc (one p : Nat) (k bias : Nat) : Nat :=
  let sm := ((2^k-1)*one)
  let q := (p >>> k) &&& ((2^(bias+1-k)-1)*one)
  let negative := one-((p >>> bias) &&& one)
  let remNZ := ((((p &&& sm)+sm) >>> k) &&& one)
  q+(negative &&& remNZ)

def fits (p : Ops) (x bits : Nat) := (x &&& ((2^bits-1)*p.one)) == x

structure Total where
  weight : Nat
  energy : Nat
  dirs : List Nat

def dot (m : List Int) (r : Row) (f : Int × Int → Int) : Int :=
  (m.zipWith (fun x c => x*f c) r).sum

def rowStep (getWeight : Ops → Nat → Nat → Nat) (checkIndex : Bool) (p : Ops) (m : List Int) (n : Nat) (acc : Total) (r : Row)
    (expected witness : Nat) : Option Total := do
  let a := shiftTrunc p.one (2^50*(p.one:Int)+dot m r Prod.fst).toNat 19 50
  let b := shiftTrunc p.one (2^50*(p.one:Int)+dot m r Prod.snd).toNat 19 50
  let bias := (2^31)*p.one
  let amag := absolute p (sub p a bias)
  let bmag := absolute p (sub p b bias)
  let energy := ((square p amag 30+square p bmag 30) >>> 25) &&& ((2^40-1)*p.one)
  let ix := indicesWithUnit p.one energy n
  let w := getWeight p ix witness
  guard (fits p energy 32 && (!checkIndex || ix == expected) && fits p w 24)
  let ar : Int := (a:Int)-(bias:Int)
  let ai : Int := (b:Int)-(bias:Int)
  let bits := planes p.one w 24 0
  let next := r.tail.zipWith (fun c old =>
    let d := (2^62*(p.one:Int)+c.1*ar+c.2*ai).toNat
    old+rawMul (shiftTrunc p.one d 30 62) bits) acc.dirs
  return ⟨acc.weight+w,acc.energy+rawMul energy bits,next⟩

def readRows (getWeight : Ops → Nat → Nat → Nat) (checkIndex : Bool) (p : Ops) (m : List Int) (n : Nat) :
    List Row → List Nat → List Nat → Total → Option Total
  | [], [], [], acc => some acc
  | row::rows, i::indices, w::weights, acc => do
    let next ← rowStep getWeight checkIndex p m n acc row i w
    readRows getWeight checkIndex p m n rows indices weights next
  | _, _, _, _ => none

def finishPacked (p : Ops) (m h : List Nat) (n hh rad : Nat) (s : Total) : Bool :=
  let energy := sub p s.energy (14*s.weight)
  let err := (4*s.weight+1048576*p.one) <<< 14
  let pen := ((s.dirs.zip m).zipWith (fun (d,z) w =>
    let g := sub p (shl p (sub p d (s.weight <<< 32)) 14)
      (shl p ((238453079*z) &&& p.mask) 20)
    (rawMul (absolute p g+err) (planes p.one w 15 0)) &&& p.mask) h).sum &&& p.mask
  let v := sub p (sub p (sub p (shl p energy 28) (shl p (238453079*n) 20)) (shl p pen 1))
     (shl p (13*hh) 45)
  let final := sub p ((6*v) &&& p.mask) (shl p rad 59)
  ge p final p.one == p.one && sign p final == 0

def runBatch (getWeight : Ops → Nat → Nat → Nat) (checkIndex : Bool) (batch : Batch) : Bool := Id.run do
  let p := ops batch.lanes
  unless (batch.lanes>0 && batch.mids.length==8 && batch.widths.length==8) do return false
  unless (batch.mids.all (fun x => fits p x 16 && ge p (32768*p.one) x == p.one)) do return false
  unless (batch.widths.all (fun x => fits p x 15 && ge p (16384*p.one) x == p.one)) do return false
  let m := batch.mids.map (fun x => sub p x (16384*p.one))
  let n := 268435456*p.one + (m.map (fun z => square p (absolute p z) 15)).sum
  let h := batch.widths
  let hh := (h.map (fun z => square p z 15)).sum
  let rad := batch.radius
  unless (fits p rad 17 && ge p (square p rad 17) hh == p.one) do return false
  let nz := ge p rad p.one
  unless (ge p (square p (rad-nz) 17) hh == p.one-nz) do return false
  let sm := (16384*(p.one:Int)) :: batch.mids.map (fun x : Nat => (x:Int)-16384*(p.one:Int))
  let some s := readRows getWeight checkIndex p sm n Samples.rows batch.indices batch.weights ⟨0,0,List.replicate 8 0⟩ | return false
  return finishPacked p m h n hh rad s

def check (batch : Batch) := runBatch (fun _ _ w => w) true batch

end PN4.CrossLeaf.Full

