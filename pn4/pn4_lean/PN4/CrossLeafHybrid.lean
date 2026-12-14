import PN4.CrossLeafCore
import PN4.StrictFinish

/-! Each 128-bit slot represents a different input box. Centre coordinates and
rounded amplitudes use signed positional polynomials before the positive
bias is added. Grid division and lookup in this variant are scalar. -/
namespace PN4.CrossLeaf.Hybrid
open PN4.Certificate PN4.StrictFast

def natPoly (values : List Nat) : Nat := values.foldr (fun v rest => v + (rest <<< 128)) 0
def intPoly (values : List Int) : Int := values.foldr (fun v rest => v + (radix:Int)*rest) 0
def dot (xs : List Int) (row : Row) (f : Int × Int → Int) : Int :=
  (xs.zipWith (fun x p => x*f p) row).sum

structure Projected where
  realParts : Int
  imagParts : Int
  weights : Nat
  energies : Nat
  ok : Bool

def project (lookup : Nat → Int) : List Int → Nat → Nat → Projected
  | [], _, _ => ⟨0,0,0,0,true⟩
  | den::dens, re, im =>
    let ar := ((↑(re%radix) : Int)-2^50).tdiv 524288
    let ai := ((↑(im%radix) : Int)-2^50).tdiv 524288
    let s := (ar*ar+ai*ai)/T
    let ix := min K (max 1 (up ((s+14)*8*K) den))
    let w := lookup ix.toNat
    let tail := project lookup dens (re >>> 128) (im >>> 128)
    ⟨ar + (radix:Int)*tail.realParts,ai+(radix:Int)*tail.imagParts,
      w.toNat+(tail.weights <<< 128),(w*s).toNat+(tail.energies <<< 128),
      (0 ≤ w && w < 16777216) && tail.ok⟩

def truncDir (unit p : Nat) : Nat :=
  let low := (2^30-1)*unit
  let q := (p >>> 30) &&& ((2^34-1)*unit)
  let negative := unit - ((p >>> 62) &&& unit)
  let nonzero := ((((p &&& low)+low) >>> 30) &&& unit)
  q+(negative &&& nonzero)

structure Sums where
  weights : Nat
  energies : Nat
  dirs : List Nat
  ok : Bool

def accumulate (lookup : Nat → Int) (m : List Int) (norms : List Int) (unit : Nat) (acc : Sums) (row : Row) : Sums :=
  let re := (2^50*(unit:Int) + dot m row Prod.fst).toNat
  let im := (2^50*(unit:Int) + dot m row Prod.snd).toNat
  let r := project lookup norms re im
  let wp := planes unit r.weights 24 0
  let mask := (modulus-1)*unit
  let next := row.tail.zipWith (fun p a =>
    let v := ((2^62)*(unit:Int)+p.1*r.realParts+p.2*r.imagParts).toNat
    a+fromPlanes mask (truncDir unit v) wp) acc.dirs
  ⟨acc.weights+r.weights,acc.energies+r.energies,next,acc.ok && r.ok⟩

def finishAll : List Box → Sums → Bool
  | [], s => s.ok
  | b::tail, s =>
    let sw : Int := s.weights%radix
    let se : Int := (↑(s.energies%radix) : Int)-14*sw
    let d (j : Fin 8) : Int := (↑((s.dirs.getD j.val 0)%radix) : Int)-4294967296*sw
    StrictFinish.finish b sw se d s.ok &&
    finishAll tail ⟨s.weights >>> 128,s.energies >>> 128,s.dirs.map (· >>> 128),s.ok⟩

def batchCheck (lookup : Nat → Int) (keys : List Nat) : Bool :=
  let boxes := keys.map unpackBox
  let unit := natPoly (boxes.map fun _ => 1)
  let m := (J*(unit:Int)) :: indices8.map (fun j => intPoly (boxes.map (fun b => mid b j)))
  let norms := boxes.map (fun b => tickNorm (mid b))
  let total := Samples.rows.foldl (accumulate lookup m norms unit) ⟨0,0,List.replicate 8 0,true⟩
  finishAll boxes total

end PN4.CrossLeaf.Hybrid
