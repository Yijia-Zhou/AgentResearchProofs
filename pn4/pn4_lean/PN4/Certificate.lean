import Std

namespace PN4.Certificate

/-- Closed endpoints in units of 1/16384, ordered Re z₁, Im z₁, …, Im z₄. -/
abbrev Box := List (Int × Int)
abbrev Row := List (Int × Int)

def J : Int := 16384
def T : Int := 33554432
def A : Int := 1073741824
def B : Int := 1048576
def K : Int := 262144
def threshold : Int := 238453079

def root : Box :=
  [(0,J), (0,10240), (0,J), (-10240,10240), (-J,J), (-J,J), (-4736,4736), (-4736,4736)]

def half (box : Box) (axis : Nat) (right : Bool) : Box :=
  box.modify axis fun (lo, hi) =>
    let mid := (lo + hi) / 2
    if right then (mid,hi) else (lo,mid)

def descend (box : Box) (path : List (Nat × Bool)) : Box :=
  path.foldl (fun b (j,r) => half b j r) box

def sq (x : Int) := x*x
def mag (x : Int) : Int := x.natAbs
def up (x n : Int) := (x+n-1)/n

def mids (b : Box) := b.map fun (lo,hi) => (lo+hi)/2
def widths (b : Box) := b.map fun (lo,hi) => (hi-lo)/2
def least (b : Box) := b.map fun (lo,hi) => max 0 (max lo (-hi))
def most (b : Box) := b.map fun (lo,hi) => max (mag lo) (mag hi)
def pairSq (xs : List Int) (j : Nat) := sq (xs.getD j 0) + sq (xs.getD (j+1) 0)
def norm (xs : List Int) := (xs.map sq).sum

/-- Integer dot product followed by signed truncation, as in the independent review. -/
def amplitude (row : Row) (m : List Int) : Int × Int :=
  let products := (J :: m).zipWith (fun x (r,i) => (x*r,x*i)) row
  ((products.map Prod.fst).sum.tdiv 524288, (products.map Prod.snd).sum.tdiv 524288)

def cSqrt (x : Int) : Int :=
  let r := x.toNat.sqrt
  if r*r = x.toNat then r else r+1

/-- The independent review's first 9 geometric and analytic predicates, in integer ticks. -/
def domainMargin (b : Box) (r : Nat) : Int :=
  let small := least b
  let large := most b
  if 1 ≤ r && r ≤ 3 then pairSq small (2*(r-1)) - J*J
  else if r = 4 || r = 5 then
    let j := 2*(r-4)
    4*small.getD (j+1) 0 - 3*(b.getD j (0,0)).2
  else if 6 ≤ r && r ≤ 8 then pairSq small 6 - pairSq large (2*(r-6))
  else if r = 9 then
    48*pairSq small 6 - J*J - ([0,2,4].map fun j => min (J*J) (pairSq large j)).sum
  else -1

def capMargin (b : Box) (row : Row) : Option Int :=
  let m := mids b
  let a := amplitude row m
  let lower := (sq a.1 + sq a.2)/T - 14
  let perp := J*J + norm m - lower*8
  if perp < 0 then none else
    let radius := cSqrt (4096*norm (widths b)) + cSqrt (4096*perp)
    some (4096*(J*J + norm (least b)) - 90*sq radius)

/-- Each weight comes with its grid index. The transcendental calibration of the
    supplied integer weights and rounded row coefficients is a separate obligation. -/
structure Weight where
  index : Int
  value : Int
deriving Repr

def strictMargin (b : Box) (rows : List Row) (weights : List Weight) : Option Int := do
  guard (b.length == 8 && rows.length == 30 && weights.length == 30)
  let m := mids b
  let h := widths b
  let n := J*J + norm m
  let mut energy : Int := 0
  let mut sumW : Int := 0
  let mut grad : List Int := List.replicate 8 0
  for (row, w) in rows.zip weights do
    guard (row.length == 9)
    let a := amplitude row m
    let s := (sq a.1 + sq a.2) / T
    let ix := min K (max 1 (up ((s+14)*8*K) n))
    guard (w.index == ix && w.value ≥ 0)
    energy := energy + s*w.value
    sumW := sumW + w.value
    grad := grad.zipWith (fun g (r,i) => g + w.value*((r*a.1+i*a.2).tdiv A)) row.tail
  let spread := ((grad.zip m).zipWith
    (fun (g,x) rad => 2*mag (g.tdiv B - (threshold*x).tdiv J)*rad) h).sum
  let w := up sumW B
  return energy/B - up (threshold*n) (J*J) - 14*w - up spread J
    - up (2*(4*w+3)*h.sum) J - up (T*cSqrt (norm h)) (6*J) - up (13*T*norm h) (J*J)

def competitorMargin (b : Box) (row : Row) : Int :=
  let h := widths b
  let a := amplitude row (mids b)
  let spread := h.zipWith (fun u (r,i) => (u*mag r, u*mag i)) row.tail
  let r := mag a.1 + up (spread.map Prod.fst).sum 524288 + 2
  let i := mag a.2 + up (spread.map Prod.snd).sum 524288 + 2
  pairSq (least b) 6 * sq (T/J) - sq r - sq i

inductive Tree where
  | split (axis : Nat) (left right : Tree)
  | domain (reason : Nat) (expected : Int)
  | strict (w : List Weight) (expected : Int)
  | cap (row : Row) (expected : Int)

def accepted (rows : List Row) (b : Box) : Tree → Bool
  | .split j l r =>
    let p := b.getD j (0,0)
    j < 8 && p.1 < p.2 && (p.2-p.1)%4 == 0 &&
      accepted rows (half b j false) l && accepted rows (half b j true) r
  | .domain why m =>
    let margin := if 10 ≤ why && why ≤ 34 then competitorMargin b (rows.getD (why-5) []) else domainMargin b why
    margin == m && (if why == 9 then 0 ≤ m else 0 < m)
  | .strict w m => strictMargin b rows w == some m && 0 < m
  | .cap row m => capMargin b row == some m && 0 ≤ m

end PN4.Certificate
