import PN4.EqualityFastCore

namespace PN4.StrictFast

/-- Sixteen unsigned bits encode each endpoint after adding 16384. -/
def unpackBox (key : Nat) : Certificate.Box := (List.range 8).map fun j =>
  (Int.ofNat ((key >>> (32*j)) % 65536) - 16384,
   Int.ofNat ((key >>> (32*j+16)) % 65536) - 16384)

/-- Each of the thirty packed unsigned entries reserves 19 low bits for the
    grid index and 24 high bits for the nonnegative weight. -/
def unpackWeights (key : Nat) : List Certificate.Weight := (List.range 30).map fun j =>
  let entry := key >>> (43*j)
  ⟨(entry % 524288 : Nat), ((entry >>> 19) % 16777216 : Nat)⟩

def packedCheck (q : Nat × Nat) : Bool := check (unpackBox q.1) (unpackWeights q.2)

end PN4.StrictFast
