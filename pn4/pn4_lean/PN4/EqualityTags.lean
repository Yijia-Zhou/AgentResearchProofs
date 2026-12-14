import PN4.EqualityTable

namespace PN4.Equality
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def count (i : Label) (d : Fin 6) (t : Fin 4) : Nat :=
  ∑ n : I5, if tag i d n = t then 1 else 0

def spectrum (own : Bool) : Fin 4 → Nat :=
  if own then ![3,2,0,0] else ![1,0,2,2]

theorem multiplicities : ∀ (b : Fin 6) (p : Fin 10) (l : I5) d t,
    count (b,p,l) d t = spectrum (b == d) t := by decide +kernel

def key (f : Fin 6 → I5 → Fin 4) : Nat :=
  ∑ d, ∑ n, (f d n).val * 4^(5*d.val+n.val)

def recover (v : Nat) : Option Nat :=
  (List.range 300).find? (fun n => words[n]! == v)

private theorem recovers : ∀ (b : Fin 6) (p : Fin 10) (l : I5),
    recover (key (tag (b,p,l))) = some (50*b.val+5*p.val+l.val) := by decide +kernel

theorem tag_injective : Function.Injective tag := by
  rintro ⟨b,p,l⟩ ⟨d,q,m⟩ h
  have hh := congrArg (fun s => recover (key s)) h
  change recover (key (tag (b,p,l))) = recover (key (tag (d,q,m))) at hh
  rw [recovers,recovers,Option.some.injEq] at hh
  have hb : b = d := Fin.ext (by omega)
  have hp : p = q := Fin.ext (by omega)
  have hl : l = m := Fin.ext (by omega)
  simp [hb,hp,hl]

theorem pair_lt : ∀ i, (pair i).1 < (pair i).2 := by decide +kernel
theorem pair_all : ∀ j k : I5, j < k → ∃ i, pair i = (j,k) := by decide +kernel

theorem family_range : family = Set.range state := by
  ext ρ
  constructor
  · rintro ⟨b,j,k,l,h,rfl⟩
    obtain ⟨p,hp⟩ := pair_all j k h
    cases b with
    | none => exact ⟨(0,p,l),by simp [state,basis,hp]⟩
    | some a => exact ⟨(a.succ,p,l),by simp [state,basis,hp]⟩
  · rintro ⟨⟨b,p,l⟩,rfl⟩
    exact ⟨basis b, (pair p).1, (pair p).2, l, pair_lt p, rfl⟩

end PN4.Equality
