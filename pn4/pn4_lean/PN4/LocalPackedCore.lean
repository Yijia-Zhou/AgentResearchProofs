import Std

namespace PN4.Local.PackedCap
abbrev Table := Nat → Fin 5 → Int × Int
def field (p start bits : Nat) := (p >>> start) % 2^bits
def atBox (p i : Nat) : Int × Int :=
  ((field p (56+32*i) 16:Int)-32768,(field p (72+32*i) 16:Int)-32768)

def check (rows : Table) (p : Nat) : Bool :=
  let r := rows (field p 0 8)
  let u : Int := field p 8 24
  let h : Int := field p 32 24
  let p0 := atBox p 0
  let v0 := p0.1+p0.2
  let n0 := max 0 (max p0.1 (-p0.2))
  let d0 := p0.2-p0.1
  let p1 := atBox p 1
  let v1 := p1.1+p1.2
  let n1 := max 0 (max p1.1 (-p1.2))
  let d1 := p1.2-p1.1
  let p2 := atBox p 2
  let v2 := p2.1+p2.2
  let n2 := max 0 (max p2.1 (-p2.2))
  let d2 := p2.2-p2.1
  let p3 := atBox p 3
  let v3 := p3.1+p3.2
  let n3 := max 0 (max p3.1 (-p3.2))
  let d3 := p3.2-p3.1
  let p4 := atBox p 4
  let v4 := p4.1+p4.2
  let n4 := max 0 (max p4.1 (-p4.2))
  let d4 := p4.2-p4.1
  let p5 := atBox p 5
  let v5 := p5.1+p5.2
  let n5 := max 0 (max p5.1 (-p5.2))
  let d5 := p5.2-p5.1
  let p6 := atBox p 6
  let v6 := p6.1+p6.2
  let n6 := max 0 (max p6.1 (-p6.2))
  let d6 := p6.2-p6.1
  let p7 := atBox p 7
  let v7 := p7.1+p7.2
  let n7 := max 0 (max p7.1 (-p7.2))
  let d7 := p7.2-p7.1
  let X := (r 0).1 * 32768 + ((r 1).1*v0+(r 1).2*v1)+((r 2).1*v2+(r 2).2*v3)+((r 3).1*v4+(r 3).2*v5)+((r 4).1*v6+(r 4).2*v7)
  let Y := -(r 0).2 * 32768 + ((r 1).1*v1-(r 1).2*v0)+((r 2).1*v3-(r 2).2*v2)+((r 3).1*v5-(r 3).2*v4)+((r 4).1*v7-(r 4).2*v6)
  let er := 10*((32768:Int)+(v0.natAbs:Int)+(v1.natAbs:Int)+(v2.natAbs:Int)+(v3.natAbs:Int)+(v4.natAbs:Int)+(v5.natAbs:Int)+(v6.natAbs:Int)+(v7.natAbs:Int))
  let low := (max 0 ((X.natAbs:Int)-er))^2 + (max 0 ((Y.natAbs:Int)-er))^2
  let N := (32768:Int)^2 + v0^2+v1^2+v2^2+v3^2+v4^2+v5^2+v6^2+v7^2
  let W := d0^2+d1^2+d2^2+d3^2+d4^2+d5^2+d6^2+d7^2
  let L := (16384:Int)^2 + n0^2+n1^2+n2^2+n3^2+n4^2+n5^2+n6^2+n7^2
  decide ((N*1000000000^2-low)*1024 ≤ u^2*1000000000^2 ∧ W*1024 ≤ h^2 ∧
    90*(u+h)^2 ≤ 4096*L)

end PN4.Local.PackedCap

