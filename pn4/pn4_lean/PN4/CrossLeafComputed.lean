import PN4.CrossLeafFull
import PN4.CrossLogModel

namespace PN4.CrossLeaf.Full

def normalizationStep (p : Ops) (k : Nat) (v : Nat × Nat) : Nat × Nat :=
  let f := ge p ((2^(19-k)-1)*p.one) v.1
  (v.1 + (((v.1 <<< k)-v.1) &&& spread f),v.2+k*f)

def classes (one bits : Nat) : List Nat :=
  [3,2,1,0].foldl (fun parts k =>
    let b := (bits >>> k) &&& one
    parts.flatMap fun f => let yes := f &&& b; [f-yes,yes]) [one]

def coeffs : List Nat := (List.range 16).map fun k =>
  LogModel.c0[k]!.toNat + (LogModel.c1[k]!.toNat <<< 32) +
  (LogModel.c2[k]!.toNat <<< 64) + (LogModel.c3[k]!.toNat <<< 96)

/-- Coefficients are packed once in adjacent 32-bit fields. Flags from the
16 disjoint mantissa classes select exactly one coefficient tuple in each slot. -/
def modelWeight (p : Ops) (ix : Nat) : Nat :=
  let (m,e) := [16,8,4,2,1].foldl (fun v k => normalizationStep p k v) (ix,0)
  let j := ((m >>> 14) &&& (15*p.one))
  let cs := ((classes p.one j).zipWith (·*·) coeffs).sum
  let mask := (2^32-1)*p.one
  let coeff (k : Nat) := (cs >>> (32*k)) &&& mask
  let h := m &&& ((2^14-1)*p.one)
  let bits := planes p.one h 14 0
  let q (z : Nat) := ((rawMul z bits) >>> 18) &&& mask
  let r2 := coeff 2 - q (coeff 3)
  let r1 := coeff 1 - q r2
  let lhs := e*2977044472
  let rhs := coeff 0 + q r1 + 2048*p.one
  (((sub p lhs rhs &&& spread (ge p lhs rhs)) >>> 12) &&& ((2^24-1)*p.one))

def checkModel (lanes : Nat) (mids widths : List Nat) (radius : Nat) : Bool :=
  let unused := List.replicate 30 0
  runBatch (fun p ix _ => modelWeight p ix) false ⟨lanes,mids,widths,radius,unused,unused⟩

end PN4.CrossLeaf.Full

