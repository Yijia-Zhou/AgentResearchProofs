import PN4.CrossLeafHybrid
import PN4.StrictWideConstants

namespace PN4.CrossLeaf.Frames
open PN4.Certificate PN4.StrictFast
def stride : Nat := 640
def fieldRadix : Nat := 2^640

def natPoly (vs : List Nat) := vs.foldr (fun x tail => x+(tail <<< stride)) 0
def intPoly (vs : List Int) := vs.foldr (fun x tail => x+(fieldRadix:Int)*tail) 0

structure Readings where
  realParts : Int
  imagParts : Int
  weights : Nat
  energies : Nat
  ok : Bool

def project (lookup : Nat → Int) : List Int → Nat → Nat → Readings
  | [], _, _ => ⟨0,0,0,0,true⟩
  | den::dens, re, im =>
    let ar := ((↑(re%fieldRadix):Int)-2^50).tdiv 524288
    let ai := ((↑(im%fieldRadix):Int)-2^50).tdiv 524288
    let s := (ar*ar+ai*ai)/T
    let ix := min K (max 1 (up ((s+14)*8*K) den))
    let w := lookup ix.toNat
    let tail := project lookup dens (re >>> stride) (im >>> stride)
    ⟨ar+(fieldRadix:Int)*tail.realParts,ai+(fieldRadix:Int)*tail.imagParts,
      w.toNat+(tail.weights <<< stride),s.toNat+(tail.energies <<< stride),
      (0 ≤ w && w < 16777216) && tail.ok⟩

def frameProduct (unit x y : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, offset =>
    let bitPlane := (y >>> offset) &&& unit
    (frameProduct unit x y k (offset+1) <<< 1) + (x &&& ((bitPlane <<< stride)-bitPlane))

def totals (lookup : Nat → Int) (m : List Int) (norms : List Int) (unit : Nat) :
    List Row → Nat → Nat → Option Nat
  | [], _, acc => some acc
  | row::tail, k, acc => do
    let re := (2^50*(unit:Int) + Hybrid.dot m row Prod.fst).toNat
    let im := (2^50*(unit:Int) + Hybrid.dot m row Prod.snd).toNat
    let r := project lookup norms re im
    guard r.ok
    let (cr,ci) := StrictWide.dirRow[k]!
    let lanes := ((2^512-1)/(2^64-1))*unit
    let p := (2^62*(lanes:Int)+r.realParts*cr+r.imagParts*ci).toNat
    let q := Hybrid.truncDir lanes p
    let data := q+(unit <<< 512)+(r.energies <<< 576)
    totals lookup m norms unit tail (k+1) (acc+frameProduct unit data r.weights 24 0)

def finishAll : List Box → Nat → Bool
  | [], _ => true
  | b::bs, q =>
    let w : Int := Int.ofNat ((q >>> 512) % 2^64)
    let energy : Int := Int.ofNat ((q >>> 576)%2^64) - 14*w
    let g (j : Fin 8) : Int := Int.ofNat ((q >>> (64*j.val))%2^64) - 4294967296*w
    StrictFinish.finish b w energy g true && finishAll bs (q >>> stride)

def batchCheck (lookup : Nat → Int) (keys : List Nat) : Bool := Id.run do
  let boxes := keys.map unpackBox
  let unit := natPoly (boxes.map fun _ => 1)
  let m := (J*(unit:Int)) :: indices8.map (fun j => intPoly (boxes.map (fun b => mid b j)))
  let norms := boxes.map (fun b => tickNorm (mid b))
  let some v := totals lookup m norms unit Samples.rows 0 0 | return false
  return finishAll boxes v

end PN4.CrossLeaf.Frames

