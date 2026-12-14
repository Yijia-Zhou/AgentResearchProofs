import PN4.CrossLeafCore

namespace PN4.CrossLeaf

/-- The scalar index in the independent fixed-point check, defined on unsigned inputs. -/
def indexNat (s den : Nat) : Nat := min 262144 (max 1 (((s+14)*2097152+den-1)/den))

/-- Saturating long division, visiting quotient bits high first. The guard is at
bit 96 of each 128-bit cell. The chosen threshold is subtracted only in cells
with sufficient remainder. No variable-denominator machine division is used. -/
def gridSteps (one guard den : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, rem =>
    let threshold := den <<< k
    let take := ((guard+rem-threshold) >>> 96) &&& one
    let rem' := rem - (threshold &&& spread take)
    (take <<< k) + gridSteps one guard den k rem'

/-- The dividend in each lane is (s+14)·2^21−1. The positive ceiling is one
plus the floor; saturating the latter at 2^18−1 handles all out-of-range cells. -/
def indicesWithUnit (one s den : Nat) : Nat :=
  one + gridSteps one (one <<< 96) den 18 ((s <<< 21) + 29360127*one)

def indicesPacked (n s den : Nat) : Nat := indicesWithUnit (copies n 1) s den

end PN4.CrossLeaf
