import PN4.EqualityGridCore

namespace PN4.StrictFinish
open Certificate StrictFast

/-- The scalar part of the strict test after summing the 30 measured rows. -/
def finish (b : Box) (sumW sumE : Int) (sumD : Fin 8 → Int) (allOK : Bool) : Bool :=
  let m := mid b
  let h := width b
  let n := tickNorm m
  let hh := isum indices8 fun j => (h j)^2
  let rad := cSqrt hh
  let err := 16384*(4*sumW+1048576)
  let pen := isum indices8 fun j =>
    let g := 16384*sumD j-238453079*m j*1048576
    (mag g+err)*h j
  let margin := 6*(268435456*sumE-238453079*n*1048576-
    2*pen-13*1048576*33554432*hh)-1048576*33554432*16384*rad
  indices8.all (fun j => mag (m j) ≤ 16384 && m j-h j ≤ (b.getD j.val (0,0)).1 &&
      (b.getD j.val (0,0)).2 ≤ m j+h j) &&
    allOK && 0 ≤ rad && hh ≤ rad^2 && 0 < margin

theorem gridCheck_eq_finish (lookup : Nat → Int) (b : Box) :
    gridCheck lookup b =
      let ss := (gridRows lookup b).map Prod.snd
      finish b (isum ss Reading.weight) (isum ss Reading.energy)
        (fun j => isum ss (fun s => s.dir j)) (ss.all Reading.ok) := rfl

end PN4.StrictFinish
