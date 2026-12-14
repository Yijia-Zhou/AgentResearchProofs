import Std
namespace PN4.DomainInt

abbrev V8 := Fin 8 → Int × Int
abbrev V5 := Fin 5
def bounds (p : Nat) (j : Fin 8) : Int × Int :=
  (((p >>> (8+32*j.val)) % 65536 : Int)-32768, ((p >>> (24+32*j.val)) % 65536 : Int)-32768)

def mag (x : Int) : Int := x.natAbs
def near (b : V8) (i : Fin 8) := max 0 (max (b i).1 (-(b i).2))
def far (b : V8) (i : Fin 8) := max (mag (b i).1) (mag (b i).2)
def ri (j : Fin 4) : Fin 8 := ⟨2*j.val,by omega⟩
def ii (j : Fin 4) : Fin 8 := ⟨2*j.val+1,by omega⟩
def pairSq (f : Fin 8 → Int) (j : Fin 4) := (f (ri j))^2 + (f (ii j))^2

structure Ivl where
  c : Int
  r : Int
def add (x y : Ivl) : Ivl := ⟨x.c+y.c,x.r+y.r⟩
def neg (x : Ivl) : Ivl := ⟨-x.c,x.r⟩
def mul (x y : Ivl) : Ivl :=
  ⟨x.c*y.c,mag x.c*y.r + mag y.c*x.r+x.r*y.r⟩
def sum5 (x : V5 → Ivl) : Ivl :=
  add (x 0) (add (x 1) (add (x 2) (add (x 3) (x 4))))
def complexMul (z w : Ivl × Ivl) :=
  (add (mul z.1 w.1) (neg (mul z.2 w.2)),add (mul z.1 w.2) (mul z.2 w.1))
def coordinate (p : V8) (i : Fin 8) : Ivl := ⟨(p i).1+(p i).2,(p i).2-(p i).1⟩
def coordPair (p : V8) : V5 → Ivl × Ivl := Fin.cases (⟨32768,0⟩,⟨0,0⟩) fun j =>
  (coordinate p (ri j),coordinate p (ii j))

def ticks (a n j : V5) : Int × Int :=
  match (a.val*j.val^2+n.val*j.val)%5 with
  | 0 => (480191942,0)
  | 1 => (148387471,456689675)
  | 2 => (-388483441,282249742)
  | 3 => (-388483441,-282249742)
  | _ => (148387471,-456689675)

def coeff (a n j : V5) : Ivl × Ivl :=
  let t := ticks a n j
  (⟨t.1,1⟩,⟨-t.2,1⟩)

def upper (v : Ivl) := mag v.c+v.r
def column (p : V8) (a k : V5) :=
  let terms := fun j => complexMul (coeff a k j) (coordPair p j)
  (upper (sum5 fun j => (terms j).1))^2+(upper (sum5 fun j => (terms j).2))^2

inductive Reason where
  | disk (j : Fin 3)
  | sector (j : Fin 2)
  | computational (j : Fin 3)
  | large
  | column (a k : V5)

def decode (r : Nat) : Option Reason :=
  if 1 ≤ r && r ≤ 3 then some (.disk ⟨(r-1)%3,by omega⟩)
  else if 4 ≤ r && r ≤ 5 then some (.sector ⟨(r-4)%2,by omega⟩)
  else if 6 ≤ r && r ≤ 8 then some (.computational ⟨(r-6)%3,by omega⟩)
  else if r=9 then some .large
  else if 10 ≤ r && r ≤ 34 then some (.column ⟨((r-10)/5)%5,by omega⟩ ⟨(r-10)%5,by omega⟩)
  else none

def check (p : V8) : Reason → Bool
  | .disk j => 16384^2 < pairSq (near p) j.castSucc
  | .sector j => 3*(p (ri j.castSucc.castSucc)).2 < 4*near p (ii j.castSucc.castSucc)
  | .computational j => pairSq (far p) j.castSucc < pairSq (near p) 3
  | .large => 16384^2 + min (16384^2) (pairSq (far p) 0) + min (16384^2) (pairSq (far p) 1)
      + min (16384^2) (pairSq (far p) 2) ≤ 48*pairSq (near p) 3
  | .column a k => column p a k < (2147483648:Int)^2*pairSq (near p) 3

def verify (p : Nat) : Bool :=
  match decode (p%256) with
  | none => false
  | some r => check (bounds p) r

end PN4.DomainInt
