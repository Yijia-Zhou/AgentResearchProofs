import PN4.BankGlue

namespace PN4.BankGlue

/-- Nibbles are the original preorder tags, with the root at the most
significant end. Reading from the right puts the left child at the top of
the stack when a split is encountered. The node count preserves leading
zeroes (splits on axis zero). -/
private def unpackNodes : Nat → Nat → List Shape → Shape
  | 0, 0, [tree] => tree
  | 0, _, _ => .leaf .strict
  | n+1, word, stack =>
    let tag := word &&& 15
    let rest := word >>> 4
    if h : tag < 8 then
      match stack with
      | left :: right :: tail => unpackNodes n rest (.split ⟨tag,h⟩ left right :: tail)
      | _ => .leaf .strict
    else if tag == 8 then unpackNodes n rest (.leaf .strict :: stack)
    else if tag == 9 then unpackNodes n rest (.leaf .domain :: stack)
    else if tag == 10 then unpackNodes n rest (.leaf .cap :: stack)
    else .leaf .strict

/-- The caller proves coverage for the returned shape, including its original
closed-box frontiers, using `checked_cover`. -/
def unpackShape (nodes word : Nat) : Shape := unpackNodes nodes word []

example : unpackShape 5 0x01a89 =
    .split 0 (.split 1 (.leaf .cap) (.leaf .strict)) (.leaf .domain) := rfl

end PN4.BankGlue
