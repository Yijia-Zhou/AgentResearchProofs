import PN4.CrossCubic
import PN4.LogGridCore

namespace PN4.CrossLeaf.WordCode

/-- The polynomial result is a separate word, so kernel reduction evaluates
    the whole polynomial only once per block. -/
def consecutive (n first x : Nat) : Bool :=
  x < 2^(128*n) &&
    (List.range n).all (fun j => slot x j == first+j)

def calibratedWord (n first result : Nat) : Bool :=
  (List.range n).all (fun j => LogGrid.valid (first+j) (slot result j))

end PN4.CrossLeaf.WordCode
