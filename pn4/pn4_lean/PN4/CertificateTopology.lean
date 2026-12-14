import PN4.CertificateCover
import Mathlib.Data.Fintype.Sort

namespace PN4.Certificate.Topology
noncomputable section

/-- A level has exactly the declared numbers of split/strict/domain/cap nodes.
Ranking keys are original four-bit symbols, 512 slots per packed natural. -/
structure Level where
  splits : Nat
  stricts : Nat
  domains : Nat
  caps : Nat
  words : List Nat

def Level.width (d : Level) := d.splits+d.stricts+d.domains+d.caps
def Level.symbol (d : Level) (i : Nat) :=
  ((d.words.getD (i/512) 0) >>> (4*(i%512))) % 16

/-- Sorting internal nodes first, then the three leaf classes, preserves left-to-right
order within each class. The slot number as second key breaks all ties. -/
def rank (d : Level) : Equiv.Perm (Fin d.width) :=
  let f (i : Fin d.width) : Nat ×ₗ Nat := toLex (d.symbol i - 7,i.val)
  letI : LinearOrder (Fin d.width) := LinearOrder.lift' f (by
    intro i j e
    exact Fin.ext (congrArg (fun k : Nat ×ₗ Nat => (ofLex k).2) e))
  (monoEquivOfFin (Fin d.width) (Fintype.card_fin _)).toEquiv.symm

/-- Count low bits of 512 four-bit cells. Within each of the four 16-bit
lanes there are at most 128 selected cells, so summing radix-65536 digits by
reduction modulo 65535 cannot wrap. -/
def countPlane (w : Nat) : Nat :=
  let mask := (2^2048-1)/65535
  ((w &&& mask)%65535) + (((w >>> 4) &&& mask)%65535) +
    (((w >>> 8) &&& mask)%65535) + (((w >>> 12) &&& mask)%65535)

def wordSummary (w : Nat) : Nat × Nat × Nat × Nat :=
  let leaf := w >>> 3
  (countPlane leaf, countPlane (leaf &&& w), countPlane (leaf &&& (w >>> 1)),
    countPlane (leaf &&& ((w >>> 2) ||| ((w >>> 1) &&& w))))

def payloadOK (d : Level) : Bool :=
  let (l,g,c,bad) := d.words.foldl (fun (a,b,c,k) w =>
    let (m,n,p,q) := wordSummary w
    (a+m,b+n,c+p,k+q)) (0,0,0,0)
  l == d.stricts+d.domains+d.caps && g == d.domains && c == d.caps && bad == 0
def valid : Nat → List Level → Bool
  | n, [] => n == 0
  | n, d::ds => n == d.width && d.words.length == (n+511)/512 && valid (2*d.splits) ds

/-- A terminal is classified by its place in the stable ordering. The input symbol
of an internal slot also supplies its actual splitting axis. -/
inductive Located (x : Fin 8 → ℝ) : List Level → Nat → Box → Box → Nat → Prop where
  | leaf {d ds i b} (hi : i < d.width) (hb : contains b x)
      (h : d.splits ≤ (rank d ⟨i,hi⟩).val) :
      Located x (d::ds) i b b
        (if (rank d ⟨i,hi⟩).val < d.splits+d.stricts then 8
         else if (rank d ⟨i,hi⟩).val < d.splits+d.stricts+d.domains then 9 else 10)
  | child {d ds i b c tag} (hi : i < d.width) (dir : Bool)
      (hs : (rank d ⟨i,hi⟩).val < d.splits)
      (h : Located x ds (2*(rank d ⟨i,hi⟩).val + (if dir then 1 else 0))
          (half b (d.symbol i % 8) dir) c tag) :
      Located x (d::ds) i b c tag

theorem valid_cover {ds : List Level} {n i : Nat} (hv : valid n ds = true)
    (hi : i < n) {b : Box} (hb : b.length = 8) {x : Fin 8 → ℝ} (hx : contains b x) :
    ∃ c tag, Located x ds i b c tag ∧ contains c x ∧ (tag=8 ∨ tag=9 ∨ tag=10) := by
  induction ds generalizing n i b with
  | nil =>
    simp [valid] at hv
    omega
  | cons d ds ih =>
    simp [valid] at hv
    have hin : i < d.width := by omega
    by_cases hs : (rank d ⟨i,hin⟩).val < d.splits
    · obtain hl | hr := closed_split hb ⟨d.symbol i % 8, Nat.mod_lt _ (by decide)⟩ hx
      · obtain ⟨c,t,hc,hm,ht⟩ := ih hv.2 (i:=2*(rank d ⟨i,hin⟩).val + 0) (by omega)
            (by simpa [half] using hb) hl
        exact ⟨c,t,.child hin false hs hc,hm,ht⟩
      · obtain ⟨c,t,hc,hm,ht⟩ := ih hv.2 (i:=2*(rank d ⟨i,hin⟩).val + 1) (by omega)
            (by simpa [half] using hb) hr
        exact ⟨c,t,.child hin true hs hc,hm,ht⟩
    · refine ⟨b,_,.leaf hin hx (by omega),hx,?_⟩
      split_ifs <;> simp

end
end PN4.Certificate.Topology
