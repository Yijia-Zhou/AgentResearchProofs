import PN4.EqualityPacked

namespace PN4.StrictFast
open PN4.Certificate

def readGrid (lookup : Nat → Int) (m : List Int) (n : Int) (i : Index) : Weight × Reading :=
  let row := Samples.rows.getD (atIndex i) []
  let a := amplitude row m
  let s := (sq a.1+sq a.2)/T
  let ix := min K (max 1 (up ((s+14)*8*K) n))
  let w := lookup ix.toNat
  (⟨ix,w⟩, ⟨w,w*(s-14), fun j =>
    let p := row.getD j.succ.val (0,0)
    w*((p.1*a.1+p.2*a.2).tdiv A), 0 ≤ w⟩)

def tickNorm (m : Fin 8 → Int) := 268435456+isum indices8 (fun j => (m j)^2)
def gridRows (lookup : Nat → Int) (b : Box) :=
  indices.map (readGrid lookup (List.ofFn (mid b)) (tickNorm (mid b)))

/-- Requires only the endpoint key and the shared table. The 30 grid indices
    and weights are computed from the original integer coefficient rows. -/
def gridCheck (lookup : Nat → Int) (b : Box) : Bool :=
  let m := mid b
  let h := width b
  let n := tickNorm m
  let hh := isum indices8 (fun j => (h j)^2)
  let rad := cSqrt hh
  let ss := (gridRows lookup b).map Prod.snd
  let err := 16384*(4*isum ss Reading.weight+1048576)
  let pen := isum indices8 fun j =>
    let g := 16384*isum ss (fun s => s.dir j)-238453079*m j*1048576
    (mag g+err)*h j
  let margin := 6*(268435456*isum ss Reading.energy-238453079*n*1048576-
    2*pen-13*1048576*33554432*hh)-1048576*33554432*16384*rad
  indices8.all (fun j => mag (m j) ≤ 16384 && m j-h j ≤ (b.getD j.val (0,0)).1 &&
      (b.getD j.val (0,0)).2 ≤ m j+h j) &&
    ss.all Reading.ok && 0 ≤ rad && hh ≤ rad^2 && 0 < margin

end PN4.StrictFast
