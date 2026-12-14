import PN4.CrossLeafResidue
import PN4.CrossLeafFinalBounds
import PN4.CrossLeafShapeCore

namespace PN4.CrossLeaf.Full
open PN4.Certificate
set_option maxHeartbeats 600000

def rawCells {n : Nat} (x : Nat) : Fin n → Nat := fun i => slot x i
def looseNorm (m : Fin 8 → Int) : Nat := 268435456 + ∑ j, (m j).natAbs^2
def widthNorm (h : Fin 8 → Nat) : Nat := ∑ j, h j^2

theorem asEight {α : Type*} (L : List α) (d : α) (hl : L.length=8) :
    L = List.ofFn (fun i : Fin 8 => L.getD i.val d) := by
  apply List.ext_getElem
  · simp [hl]
  · intro j hj hk
    simp only [List.getElem_ofFn,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]

theorem sum_packed {n k : Nat} (f : Fin k → Fin n → Nat) :
    (List.ofFn (fun j => pack (f j))).sum = pack (fun i => ∑ j, f j i) := by
  induction k with
  | zero => simp only [List.ofFn_zero,List.sum_nil,Finset.univ_eq_empty,Finset.sum_empty];exact (pack_zero n).symm
  | succ k ih =>
    simp only [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ,ih,←pack_add]

theorem zipWithFn {α β γ : Type*} (F : α → β → γ) {k : Nat} (g : Fin k → α) (h : Fin k → β) :
    (List.ofFn g).zipWith F (List.ofFn h) = List.ofFn (fun j => F (g j) (h j)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.ofFn_succ,ih]

/-- fits checks the finite extent of a potentially arbitrary natural witness too. -/
theorem fits_canonical {n x k : Nat} (h : fits (ops n) x k = true) (hk : k≤128) :
    x = pack (rawCells (n:=n) x) ∧ ∀ i : Fin n, slot x i.val < 2^k := by
  have hc : x &&& ((2^k-1)*(ops n).one) = x := by simpa only [fits,beq_iff_eq] using h
  have small (i : Fin n) : slot x i.val < radix := Nat.mod_lt _ (by decide)
  have maskSmall : 2^k-1 < radix := by
    have hn : 2^k≤radix := Nat.pow_le_pow_right (by decide) hk
    have hpow := Nat.two_pow_pos k;omega
  have e : x = pack (rawCells (n:=n) x) := by
    apply slots_ext
    intro j
    rw [slot_pack (rawCells (n:=n) x) small]
    by_cases hi : j<n
    · simp [hi,rawCells]
    · rw [dif_neg hi,← hc,slot_and,ops_one,←copies_eq,copies,slot_pack _ (fun _ => maskSmall),dif_neg hi,Nat.and_zero]
  refine ⟨e,(fits_pack (rawCells x) small k hk).mp ?_⟩
  rwa [←e]

theorem ge_all {n} (f g : Fin n → Nat) (hf : ∀ i,f i<modulus) (hg : ∀ i,g i<modulus) :
    ge (ops n) (pack f) (pack g) = (ops n).one → ∀ i,g i≤f i := by
  intro h i
  rw [ge_pack f g hf hg,ops_one] at h
  have hi := slot_congr h (fun j => by split <;> decide) (fun _ => by decide) i
  split at hi <;> omega

theorem bounded_word {n : Nat} (x k cap : Nat) (hk : k≤96) (hc : cap<modulus)
    (hfits : fits (ops n) x k = true) (hle : ge (ops n) (cap*(ops n).one) x = (ops n).one) :
    x = pack (rawCells (n:=n) x) ∧ ∀ i : Fin n, slot x i.val ≤ cap := by
  obtain ⟨e,small⟩ := fits_canonical hfits (by omega)
  have hm (j : Fin n) : rawCells x j < modulus :=
    (small j).trans_le (Nat.pow_le_pow_right (by decide) hk)
  rw [ops_one,←copies_eq,e] at hle
  exact ⟨e,ge_all (fun _=>cap) (rawCells x) (fun _=>hc) hm (by simpa only [ops_one,copies] using hle)⟩

theorem square_pack {n} (f : Fin n → Nat) (k : Nat) (hk : k≤96) (h : ∀ i,f i<2^k) :
    square (ops n) (pack f) k = pack (fun i => (f i)^2) := by
  simpa [square,pow_two] using rawMul_packed f f
    (fun i => (h i).trans_le (Nat.pow_le_pow_right (by decide) hk)) k (by omega) h

theorem decode_mids {n} (ms : List Nat) (hlen : ms.length=8)
    (h : ∀ j : Fin 8, let x := ms.getD j.val 0
      ; fits (ops n) x 16 = true ∧ ge (ops n) (32768*(ops n).one) x = (ops n).one) :
    (ms.map (fun x => sub (ops n) x (16384*(ops n).one)) =
      List.ofFn (fun j : Fin 8 => word96 (fun i : Fin n => atMid ms i.val j))) ∧
    (∀ (i : Fin n) (j : Fin 8), |atMid ms i.val j| ≤ 16384) ∧
    (∀ j : Fin 8, pack (fun i : Fin n => slot (ms.getD j.val 0) i.val) = ms.getD j.val 0) := by
  have H (j : Fin 8) := bounded_word (n:=n) (ms.getD j.val 0) 16 32768 (by decide) (by decide) (h j).1 (h j).2
  have bound (i : Fin n) (j : Fin 8) : |atMid ms i.val j| ≤ 16384 := by
    unfold atMid;have H' := (H j).2 i
    change |(slot (ms.getD j.val 0) i.val : Int) - 16384| ≤ 16384
    rw [abs_le];omega
  refine ⟨?_,bound,fun j => (H j).1.symm⟩
  conv => lhs;rw [asEight ms 0 hlen,List.map_ofFn]
  congr 1;funext j
  change sub (ops n) (ms.getD j.val 0) (16384*(ops n).one) = _
  rw [(H j).1,ops_one,←copies_eq,copies,direct_word (fun _ : Fin n => 16384) (fun _=>by decide),
    direct_word (rawCells (ms.getD j.val 0)) (fun i => ((H j).2 i).trans_lt (by decide)),word96_sub]
  rfl

theorem decode_widths {n} (hs : List Nat) (hlen : hs.length=8)
    (h : ∀ j : Fin 8, let x := hs.getD j.val 0
      ; fits (ops n) x 15 = true ∧ ge (ops n) (16384*(ops n).one) x = (ops n).one) :
    hs = List.ofFn (fun j : Fin 8 => pack (rawCells (n:=n) (hs.getD j.val 0))) ∧
    ∀ (i : Fin n) (j : Fin 8), slot (hs.getD j.val 0) i.val ≤ 16384 := by
  have H (j : Fin 8) := bounded_word (n:=n) (hs.getD j.val 0) 15 16384 (by decide) (by decide) (h j).1 (h j).2
  refine ⟨(asEight hs 0 hlen).trans ?_,fun i j => (H j).2 i⟩
  congr 1;funext j;exact (H j).1

theorem midpoint_norm_pack {n} (m : Fin n → Fin 8 → Int) (hm : ∀ i j, |m i j| ≤ 16384) :
    268435456*(ops n).one + ((List.ofFn fun j => word96 (fun i => m i j)).map
      (fun z => square (ops n) (absolute (ops n) z) 15)).sum =
    pack (fun i => looseNorm (m i)) := by
  have H (j : Fin 8) : absolute (ops n) (word96 fun i => m i j) = pack (fun i => (m i j).natAbs) :=
    word96_abs _ (fun i => (hm i j).trans_lt (by decide))
  have sm (j : Fin 8) (i : Fin n) : (m i j).natAbs < 2^15 := by
    have hh : (m i j).natAbs ≤ 16384 := by exact_mod_cast (show ((m i j).natAbs:Int)≤16384 by simpa using hm i j)
    omega
  simp only [List.map_ofFn,Function.comp_def,H,square_pack _ 15 (by decide) (sm _),sum_packed]
  rw [ops_one,←copies_eq,copies,←pack_add]
  rfl

theorem width_norm_pack {n} (h : Fin n → Fin 8 → Nat) (hh : ∀ i j, h i j ≤ 16384) :
    ((List.ofFn fun j => pack (fun i => h i j)).map (fun z => square (ops n) z 15)).sum =
      pack (fun i => widthNorm (h i)) := by
  have small (j : Fin 8) (i : Fin n) : h i j < 2^15 := (hh i j).trans_lt (by decide)
  simp only [List.map_ofFn,Function.comp_def,square_pack _ 15 (by decide) (small _),sum_packed,widthNorm]

theorem tickNorm_cast (m : Fin 8 → Int) : (looseNorm m : Int) = StrictFast.tickNorm m := by
  unfold looseNorm StrictFast.tickNorm
  simp [StrictFast.isum,StrictFast.indices8,List.map_ofFn,List.sum_ofFn,sq_abs,Fin.sum_univ_succ]
theorem looseNorm_bounds (m : Fin 8 → Int) (hm : ∀ j, |m j| ≤ 16384) :
    0 < looseNorm m ∧ looseNorm m < 2^32 := by
  have H j : (m j).natAbs ≤ 16384 := by exact_mod_cast (show ((m j).natAbs:Int)≤16384 by simpa using hm j)
  have hi : (∑ j, (m j).natAbs^2) ≤ ∑ _j : Fin 8, (16384:Nat)^2 :=
    Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left (H j) 2
  unfold looseNorm;norm_num at hi ⊢;omega

theorem widthNorm_bounds (h : Fin 8 → Nat) (hh : ∀ j,h j ≤ 16384) : widthNorm h < 2^32 := by
  have hi : widthNorm h ≤ ∑ _j : Fin 8, (16384:Nat)^2 :=
    Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left (hh j) 2
  norm_num at hi ⊢;omega

/-- Both packed radius guards imply that every supplied coordinate is the exact
scalar ceil-square-root, including zero and all perfect squares. -/
theorem radius_pack {n} (hh : Fin n → Nat) (hrange : ∀ i, hh i < 2^32) (rad : Nat)
    (hfits : fits (ops n) rad 17 = true)
    (upper : ge (ops n) (square (ops n) rad 17) (pack hh) = (ops n).one)
    (lower : let nz := ge (ops n) rad (ops n).one
      ; ge (ops n) (square (ops n) (rad-nz) 17) (pack hh) = (ops n).one-nz) :
    rad = pack (rawCells (n:=n) rad) ∧ ∀ i : Fin n,
      slot rad i.val < 2^17 ∧ cSqrt (hh i:Int) = (slot rad i.val:Int) ∧ hh i ≤ (slot rad i.val)^2 := by
  obtain ⟨e,small⟩ := fits_canonical hfits (by decide)
  let r : Fin n → Nat := rawCells rad
  let bit (i : Fin n) : Nat := if 1≤r i then 1 else 0
  have sm (i) : r i < 2^17 := small i
  have smSq (v : Nat) (hv : v<2^17) : v^2 < modulus :=
    (Nat.pow_le_pow_left hv.le 2).trans_lt (by decide : (2^17:Nat)^2<modulus)
  have hm (i) : hh i<modulus := (hrange i).trans (by decide)
  have R : rad = pack r := e
  have B (i : Fin n) : bit i ≤ 1 := by unfold bit;split <;> omega
  have BR (i : Fin n) : bit i ≤ r i := by unfold bit;split <;> omega
  have hbit : ge (ops n) rad (ops n).one = pack bit := by
    rw [R,ops_one,copies,ge_pack _ _ (fun i => (sm i).trans (by decide)) (fun _ => by decide)]
  have hs (i : Fin n) : r i-bit i < 2^17 := (Nat.sub_le ..).trans_lt (sm i)
  rw [R,square_pack r 17 (by decide) sm] at upper
  have UL := ge_all _ _ (fun i => smSq _ (sm i)) hm upper
  dsimp only at lower
  rw [hbit,R,←pack_sub _ _ BR,square_pack _ 17 (by decide) hs,
    ge_pack _ _ (fun i => smSq _ (hs i)) hm,ops_one,copies,←pack_sub _ _ B] at lower
  refine ⟨e,fun i => ⟨small i,ceil_root_unique _ _ (UL i) ?_,UL i⟩⟩
  intro hp
  have H := slot_congr lower (fun j => by split <;> decide)
    (fun j => (Nat.sub_le 1 _).trans_lt (by decide)) i
  have hb : bit i=1 := by simp [bit,show 1≤r i by exact hp]
  rw [hb] at H
  change (r i-1)^2 < hh i
  split at H <;> omega

end PN4.CrossLeaf.Full
