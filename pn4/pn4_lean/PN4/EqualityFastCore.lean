import PN4.CertificateSamples

namespace PN4.StrictFast
open PN4.Certificate

abbrev Index := Option (Fin 5) × Fin 5
def indices5 : List (Fin 5) := List.ofFn id
def indices8 : List (Fin 8) := List.ofFn id
def indices : List Index :=
  (none :: indices5.map some).flatMap fun b => indices5.map fun k => (b,k)

def isum (xs : List α) (f : α → Int) : Int := (xs.map f).sum

def mid (b : Box) (j : Fin 8) := (mids b).getD j.val 0
def width (b : Box) (j : Fin 8) := (widths b).getD j.val 0
def atIndex (i : Index) := 5*(i.1.elim 0 (fun a => a.val+1))+i.2.val

structure Reading where
  weight : Int
  energy : Int
  dir : Fin 8 → Int
  ok : Bool

def reading (m : List Int) (n : Int) (ws : List Weight) (i : Index) : Reading :=
  let k := atIndex i
  let row := Samples.rows.getD k []
  let w := ws.getD k ⟨0,0⟩
  let a := amplitude row m
  let s := (sq a.1+sq a.2)/T
  let selected := min K (max 1 (up ((s+14)*8*K) n))
  ⟨w.value, w.value*(s-14), fun j =>
      let p := row.getD j.succ.val (0,0)
      w.value*((p.1*a.1+p.2*a.2).tdiv A),
    w.index == selected && 0 ≤ w.value && k < ws.length⟩

/-- Unbounded integers and a one-pass preparation of row energies and derivatives.
    This module imports only Lean Std and the archive's checked row constants. -/
def check (b : Box) (ws : List Weight) : Bool :=
  let m := mid b
  let h := width b
  let n := 268435456 + isum indices8 (fun j => (m j)^2)
  let hh := isum indices8 (fun j => (h j)^2)
  let rad := cSqrt hh
  let ss := indices.map (reading (List.ofFn m) n ws)
  let err := 16384*(4*isum ss Reading.weight+1048576)
  let pen := isum indices8 fun j =>
    let g := 16384*isum ss (fun s => s.dir j) - 238453079*m j*1048576
    (mag g+err)*h j
  let margin := 6*(268435456*isum ss Reading.energy-238453079*n*1048576-
    2*pen-13*1048576*33554432*hh)-1048576*33554432*16384*rad
  indices8.all (fun j => mag (m j) ≤ 16384 && m j-h j ≤ (b.getD j.val (0,0)).1 &&
      (b.getD j.val (0,0)).2 ≤ m j+h j) &&
    ss.all Reading.ok && 0 ≤ rad && hh ≤ rad^2 && 0 < margin

end PN4.StrictFast
