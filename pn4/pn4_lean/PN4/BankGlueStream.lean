import PN4.BankGlue

namespace PN4.BankGlue
open Certificate
attribute [local irreducible] BoxSafe

/-- Each list is in the original depth-first order for its leaf class. -/
structure Streams where
  strict : List Box
  domain : List Box
  cap : List Box

private def consumeHead (box : Box) (replace : List Box → Streams) : List Box → Option Streams
  | [] => none
  | head :: rest => if box == head then some (replace rest) else none

private def consume (k : Kind) (b : Box) (s : Streams) : Option Streams :=
  match k with
  | .strict => consumeHead b (fun tail => { s with strict := tail }) s.strict
  | .domain => consumeHead b (fun tail => { s with domain := tail }) s.domain
  | .cap => consumeHead b (fun tail => { s with cap := tail }) s.cap

/-- Traverse each original split once, consuming the next exact box for its class. -/
def scan : Shape → Box → Streams → Option Streams
  | .leaf k, b, s => consume k b s
  | .split j l r, b, s =>
    match scan l (half b j false) s with
    | none => none
    | some afterLeft => scan r (half b j true) afterLeft

def streamCheck (t : Shape) (b : Box) (s d c : Checked) : Bool :=
  match scan t b ⟨s.boxes,d.boxes,c.boxes⟩ with
  | none => false
  | some rest => rest.strict.isEmpty && rest.domain.isEmpty && rest.cap.isEmpty

private def SafeList (xs : List Box) := ∀ b ∈ xs, BoxSafe b

private structure Valid (s : Streams) : Prop where
  strict : SafeList s.strict
  domain : SafeList s.domain
  cap : SafeList s.cap

private theorem consumeHead_sound (b : Box) (replace : List Box → Streams) (src : List Box)
    (hs : SafeList src) (hr : ∀ tail, SafeList tail → Valid (replace tail)) {out : Streams}
    (ok : consumeHead b replace src = some out) : BoxSafe b ∧ Valid out := by
  cases src with
  | nil => simp [consumeHead] at ok
  | cons a tail =>
    cases same : (b == a) with
    | false => simp [consumeHead,same] at ok
    | true =>
      have eq : b = a := beq_iff_eq.mp same
      have done : replace tail = out := by simpa [consumeHead,same] using ok
      refine ⟨Eq.mpr (congrArg BoxSafe eq) (hs a List.mem_cons_self), done ▸ hr tail ?_⟩
      exact fun x hx => hs x (List.mem_cons_of_mem _ hx)

private theorem scan_sound (t : Shape) :
    ∀ (b : Box), b.length = 8 → ∀ s out, Valid s →
      scan t b s = some out → BoxSafe b ∧ Valid out := by
  induction t with
  | leaf k =>
    intro b _ s out hs ok
    cases k with
    | strict =>
      exact consumeHead_sound b (fun tail => {s with strict := tail}) s.strict
        hs.strict (fun _ h => ⟨h,hs.domain,hs.cap⟩) ok
    | domain =>
      exact consumeHead_sound b (fun tail => {s with domain := tail}) s.domain
        hs.domain (fun _ h => ⟨hs.strict,h,hs.cap⟩) ok
    | cap =>
      exact consumeHead_sound b (fun tail => {s with cap := tail}) s.cap
        hs.cap (fun _ h => ⟨hs.strict,hs.domain,h⟩) ok
  | split j l r leftIH rightIH =>
    intro b hb s out hs ok
    cases hL : scan l (half b j false) s with
    | none => simp only [scan,hL,reduceCtorEq] at ok
    | some mid =>
      have left := leftIH _ (by simpa [half] using hb) _ _ hs hL
      have hR : scan r (half b j true) mid = some out := by simpa only [scan,hL] using ok
      have right := rightIH _ (by simpa [half] using hb) _ _ left.2 hR
      exact ⟨split_safe hb j left.1 right.1,right.2⟩

theorem checked_cover_stream {b : Box} (t : Shape) (s d c : Checked) (hb : b.length = 8)
    (ok : streamCheck t b s d c = true) : BoxSafe b := by
  cases walk : scan t b ⟨s.boxes,d.boxes,c.boxes⟩ with
  | none => simp [streamCheck,walk] at ok
  | some out => exact (scan_sound t b hb ⟨s.boxes,d.boxes,c.boxes⟩ out ⟨s.sound,d.sound,c.sound⟩ walk).1

end PN4.BankGlue
