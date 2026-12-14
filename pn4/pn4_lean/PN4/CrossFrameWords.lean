import Std

namespace PN4.CrossLeaf.FrameWords

/-- Spread adjacent 16-bit coordinates into slots 128 bits apart. At each
    recursion level, the upper half of each remaining group shifts to higher
    bit positions. The bank checks the decoded closed endpoints. -/
private def expandAux (padded : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x =>
    let half := 1 <<< k
    let copies := ((1 <<< (128*padded))-1)/((1 <<< (256*half))-1)
    let low := x &&& (((1 <<< (16*half))-1)*copies)
    expandAux padded k (low ||| ((x-low) <<< (112*half)))

def expand16 (depth x : Nat) : Nat := expandAux (1 <<< depth) depth x

end PN4.CrossLeaf.FrameWords
