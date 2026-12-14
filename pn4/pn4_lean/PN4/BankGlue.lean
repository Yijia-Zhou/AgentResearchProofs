import PN4.Checker

namespace PN4.BankGlue
open Certificate
attribute [local irreducible] BoxSafe

/-- The geometry below a subtree root. All leaf classes use the same closed split. -/
inductive Kind where
  | strict | domain | cap
  deriving DecidableEq

inductive Shape where
  | leaf (k : Kind)
  | split (axis : Fin 8) (left right : Shape)

/-- Original depth-first order within a class. -/
def frontier (k : Kind) (b : Box) : Shape → List Box
  | .leaf j => if k = j then [b] else []
  | .split j l r => frontier k (half b j false) l ++ frontier k (half b j true) r

theorem cover {b : Box} (t : Shape) (hb : b.length = 8)
    (h : ∀ k c, c ∈ frontier k b t → BoxSafe c) : BoxSafe b := by
  induction t generalizing b with
  | leaf k => exact h k b (by simp [frontier])
  | split j l r leftIH rightIH =>
    apply split_safe hb j
    · apply leftIH (by simpa [half] using hb)
      intro k c hc
      exact h k c (List.mem_append_left _ hc)
    · apply rightIH (by simpa [half] using hb)
      intro k c hc
      exact h k c (List.mem_append_right _ hc)

/-- A source batch carries a theorem for its entire list. Slicing and appending
only transport membership, so the expensive per-leaf checks are not repeated. -/
structure Checked where
  boxes : List Box
  sound : ∀ b ∈ boxes, BoxSafe b

def empty : Checked := ⟨[], by simp⟩

def slice (src : List Nat) (decode : Nat → Box)
    (h : ∀ p ∈ src, BoxSafe (decode p)) (start size : Nat) : Checked where
  boxes := (((src.drop start).take size).map decode)
  sound := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact h p (List.mem_of_mem_drop (List.mem_of_mem_take hp))

def append (a b : Checked) : Checked where
  boxes := a.boxes ++ b.boxes
  sound := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact a.sound c h
    · exact b.sound c h

theorem checked_cover {b : Box} (t : Shape) (s d c : Checked) (hb : b.length = 8)
    (hs : frontier .strict b t = s.boxes) (hd : frontier .domain b t = d.boxes)
    (hc : frontier .cap b t = c.boxes) : BoxSafe b := by
  apply cover t hb
  intro k q hq
  cases k with
  | strict => exact s.sound q (hs ▸ hq)
  | domain => exact d.sound q (hd ▸ hq)
  | cap => exact c.sound q (hc ▸ hq)

end PN4.BankGlue
