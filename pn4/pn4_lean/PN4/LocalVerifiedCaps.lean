import PN4.LocalCapData
import PN4.CapLeaf

namespace PN4.Local.CapBoxData
open PN4.Certificate PN4.Local.CapBoxes
attribute [local irreducible] blocks certified labels packedBox packedRow chartState

/-- Strict entropy inequality on every recorded cap box away from the equality family. -/
theorem cap_strict {b : Fin 65} {p : Nat} (hp : p ∈ blocks b) {x : Fin 8 → ℝ}
    (hx : contains (List.ofFn (packedBox p)) x) (hf : chartState x ∉ family) :
    V5 < S (chartState x) :=
  capLeaf_strict (x := x) (labels (packedRow p)) (every_cap (b := b) (p := p) (x := x) hp hx).2 hf

#print axioms cap_strict
end PN4.Local.CapBoxData




