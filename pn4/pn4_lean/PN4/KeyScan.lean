import PN4.KeyGeometry
import PN4.BankGlue

namespace PN4.Key
open Certificate BankGlue
attribute [local irreducible] BoxSafe StrictFast.unpackBox Good

structure Checked where
  keys : List Nat
  sound : ∀ k ∈ keys, Good k → BoxSafe (StrictFast.unpackBox k)

def empty : Checked := ⟨[],by simp⟩

def append (a b : Checked) : Checked :=
  ⟨a.keys++b.keys,fun k hk h => (List.mem_append.mp hk).elim
      (fun ha => a.sound k ha h) (fun hb => b.sound k hb h)⟩

structure Streams where
  strict : List Nat
  domain : List Nat
  cap : List Nat

private def take (key : Nat) (restore : List Nat → Streams) : List Nat → Option Streams
  | [] => none
  | head::tail => if key == head then some (restore tail) else none

def consume (tag : Kind) (key : Nat) (st : Streams) : Option Streams :=
  match tag with
  | .strict => take key (fun xs => {st with strict := xs}) st.strict
  | .domain => take key (fun xs => {st with domain := xs}) st.domain
  | .cap => take key (fun xs => {st with cap := xs}) st.cap

def scan : Shape → Nat → Streams → Option Streams
  | .leaf t,key,st => consume t key st
  | .split j l r,key,st =>
    let pair := children key j.val
    match scan l pair.1 st with
    | none => none
    | some rest => scan r pair.2 rest

def check (t : Shape) (key : Nat) (s d c : Checked) :=
  match scan t key ⟨s.keys,d.keys,c.keys⟩ with
  | none => false
  | some rest => rest.strict.isEmpty && rest.domain.isEmpty && rest.cap.isEmpty

private def SafeList (xs : List Nat) := ∀ k ∈ xs, Good k → BoxSafe (StrictFast.unpackBox k)
private structure Valid (s : Streams) : Prop where
  strict : SafeList s.strict
  domain : SafeList s.domain
  cap : SafeList s.cap

private theorem take_sound (k : Nat) (good : Good k) (restore : List Nat → Streams) (src : List Nat)
    (hs : SafeList src) (hr : ∀ tail, SafeList tail → Valid (restore tail)) {out : Streams}
    (ok : take k restore src=some out) : BoxSafe (StrictFast.unpackBox k) ∧ Valid out := by
  cases src with
  | nil => simp [take] at ok
  | cons a tail =>
    by_cases e : k=a
    · subst a
      have he : restore tail=out := by simpa [take] using ok
      exact ⟨hs k List.mem_cons_self good,he ▸ hr tail (fun x hx => hs x (List.mem_cons_of_mem _ hx))⟩
    · simp [take,e] at ok

private theorem scan_sound (t : Shape) : ∀ key, Good key → ∀ st out, Valid st → scan t key st=some out →
    BoxSafe (StrictFast.unpackBox key) ∧ Valid out := by
  induction t with
  | leaf k =>
    intro key hk st out hv acc
    cases k with
    | strict => exact take_sound key hk (fun xs => {st with strict:=xs}) st.strict hv.strict (fun _ h => ⟨h,hv.domain,hv.cap⟩) acc
    | domain => exact take_sound key hk (fun xs => {st with domain:=xs}) st.domain hv.domain (fun _ h => ⟨hv.strict,h,hv.cap⟩) acc
    | cap => exact take_sound key hk (fun xs => {st with cap:=xs}) st.cap hv.cap (fun _ h => ⟨hv.strict,hv.domain,h⟩) acc
  | split j l r ihl ihr =>
    intro key hk st out hv acc
    cases hl : scan l (child key j false) st with
    | none =>
      change scan l (children key j).1 st = none at hl
      simp only [scan,hl,reduceCtorEq] at acc
    | some mid =>
      have left := ihl _ (good_child hk j false) _ _ hv hl
      change scan l (children key j).1 st = some mid at hl
      have hr : scan r (child key j true) mid = some out := by simpa only [scan,hl,child,ite_true] using acc
      have right := ihr _ (good_child hk j true) _ _ left.2 hr
      rw [half_key] at left right
      exact ⟨split_safe (by simp [unpack_eq]) j left.1 right.1,right.2⟩

theorem cover (t : Shape) (key : Nat) (s d c : Checked) (hk : Good key)
    (ok : check t key s d c = true) : BoxSafe (StrictFast.unpackBox key) := by
  cases he : scan t key ⟨s.keys,d.keys,c.keys⟩ with
  | none => simp [check,he] at ok
  | some out => exact (scan_sound t key hk ⟨s.keys,d.keys,c.keys⟩ out ⟨s.sound,d.sound,c.sound⟩ he).1
end PN4.Key
