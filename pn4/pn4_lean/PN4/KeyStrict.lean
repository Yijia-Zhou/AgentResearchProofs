import PN4.KeyStrictWords
import PN4.KeyScan

namespace PN4.Key
open CrossLeaf CrossLeaf.Full
set_option maxHeartbeats 45000
attribute [local irreducible] pack slot ops atMid atWidth StrictFast.unpackBox BoxSafe words pair digit coordWords

private def lo (ms hs : List Nat) (i j : Nat) := slot (ms.getD j 0) i-slot (hs.getD j 0) i
private def hi (ms hs : List Nat) (i j : Nat) := slot (ms.getD j 0) i+slot (hs.getD j 0) i
private def lanePair (ms hs : List Nat) (i j : Nat) := pair (lo ms hs i j) (hi ms hs i j)

private theorem axis_good {n} {ms hs : List Nat} (ok : frameOK n ms hs = true) (j) (hj : j<8) :
    coordWords ms hs j = pack (fun i : Fin n => lanePair ms hs i j) ∧
    ∀ i : Fin n, slot (hs.getD j 0) i ≤ slot (ms.getD j 0) i ∧ hi ms hs i j < 65536 := by
  have okj := (List.all_eq_true (l:=List.range 8)
    (p:=fun j => coordsOK (ops n) (ms.getD j 0) (hs.getD j 0))).mp ok j (List.mem_range.mpr hj)
  unfold coordWords lanePair lo hi
  exact axis_words _ _ okj

private theorem lane_small {n} {ms hs : List Nat} (ok : frameOK n ms hs = true) (i : Fin n)
    (j : Nat) (hj : j<8) : lanePair ms hs i j < 2^32 := by
  have h := (axis_good ok j hj).2 i
  have ub : slot (ms.getD j 0) i + slot (hs.getD j 0) i < 65536 := h.2
  unfold lanePair
  exact pair_small _ _ (by unfold lo;omega) h.2

private theorem words_congr (f g : Nat → Nat) (s n : Nat) (H : ∀t,t<n → f (s+t)=g (s+t)) :
    words f s n = words g s n := by
  induction n generalizing s with
  | zero => simp only [words_zero]
  | succ n ih =>
    have a : f s = g s := by simpa using H 0 (by omega)
    have b (t : Nat) (ht : t<n) : f (s+1+t)=g (s+1+t) := by
      simpa only [show s+1+t = s+(t+1) by omega] using H (t+1) (by omega)
    rw [words_succ,words_succ,a,ih (s+1) b]

private theorem gather {n} {ms hs : List Nat} (ok : frameOK n ms hs = true) (start : Nat)
    (hstart : start+4≤8) :
    words (coordWords ms hs) start 4 = pack (fun i : Fin n => words (lanePair ms hs i) start 4) := by
  calc
    _ = words (fun j => pack (fun i : Fin n => lanePair ms hs i j)) start 4 :=
      words_congr _ _ _ _ (fun j hj => (axis_good ok (start+j) (by omega)).1)
    _ = _ := words_pack (fun j (i : Fin n) => lanePair ms hs i j) start 4

private theorem slot_read {n} {ms hs : List Nat} (ok : frameOK n ms hs = true) (start : Nat)
    (hstart : start+4≤8) (i : Fin n) :
    slot (words (coordWords ms hs) start 4) i.val = words (lanePair ms hs i) start 4 := by
  have small (t : Fin n) : words (lanePair ms hs t) start 4 < radix :=
    words_small _ start 4 (fun j hj => lane_small ok t _ (by omega))
  rw [gather ok start hstart,slot_pack _ small,dif_pos i.isLt]

private theorem lane_box {n} {ms hs : List Nat} (ok : frameOK n ms hs = true) (lane : Fin n) :
    StrictFast.unpackBox (words (lanePair ms hs lane) 0 8) = atBox n ms hs lane := by
  rw [unpack_eq,atBox]
  apply congrArg List.ofFn;funext j
  have sc (x) (hx : x<8) : lanePair ms hs lane (0+x)<2^32 := by simpa only [Nat.zero_add] using lane_small ok lane x hx
  have hL := words_digit _ 0 8 sc j.val 0 j.isLt (by decide)
  have hH := words_digit _ 0 8 sc j.val 1 j.isLt (by decide)
  simp only [Nat.add_zero,Nat.zero_add,lanePair] at hL hH
  have bound := (axis_good ok j.val j.isLt).2 lane
  have hB : hi ms hs lane j.val < 65536 := bound.2
  have lB : lo ms hs lane j.val < 65536 := by unfold hi at hB;unfold lo;omega
  unfold endpoint
  rw [hL,hH,digit_pair _ _ lB hB 0 (by decide),digit_pair _ _ lB hB 1 (by decide)]
  simp only [ite_true,Nat.one_ne_zero,ite_false,atMid,atWidth,lo,hi,Int.natCast_add,
    Int.natCast_sub bound.1,Int.ofNat_eq_natCast]
  apply Prod.ext <;> dsimp only <;> omega

theorem strictList_sound {n} (ms hs : List Nat) (ok : frameOK n ms hs = true)
    (start count : Nat) (hr : start+count≤n)
    (s : ∀ i : Fin n, BoxSafe (atBox n ms hs i)) :
    ∀ k ∈ keyList ms hs start count, BoxSafe (StrictFast.unpackBox k) := by
  intro k hk
  unfold keyList at hk
  obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hk
  obtain ⟨offset,hOffset,ht⟩ := List.mem_range'.mp hi'
  have hn : i<n := by simp only [one_mul] at ht;omega
  let lane : Fin n := ⟨i,hn⟩
  change BoxSafe (StrictFast.unpackBox (slot (words (coordWords ms hs) 0 4) lane.val +
    (slot (words (coordWords ms hs) 4 4) lane.val <<< 128)))
  rw [slot_read ok 0 (by decide) lane,slot_read ok 4 (by decide) lane,words_join,lane_box ok lane]
  exact s lane

def strict (n : Nat) (ms hs : List Nat) (s : ∀ i : Fin n, BoxSafe (atBox n ms hs i))
    (start count : Nat) : Checked :=
  if hh : frameOK n ms hs = true ∧ start+count≤n then
    ⟨keyList ms hs start count,fun k hk _ => strictList_sound ms hs hh.1 start count hh.2 s k hk⟩
  else empty

end PN4.Key
