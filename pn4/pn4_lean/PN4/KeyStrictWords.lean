import PN4.KeyStrictCore
import PN4.KeyGeometry
import PN4.CrossLeafGeomSound

namespace PN4.Key
open CrossLeaf CrossLeaf.Full
set_option maxHeartbeats 170000
attribute [local irreducible] pack ops words digit

theorem digit_pair (lo hi : Nat) (hl : lo<65536) (hh : hi<65536) (e : Nat) (he : e<2) :
    digit (pair lo hi) e = if e=0 then lo else hi := by
  interval_cases e <;> simp only [digit,pair,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  all_goals norm_num [base] at * <;> omega

theorem pair_small (lo hi : Nat) (hl : lo<65536) (hh : hi<65536) : pair lo hi<2^32 := by
  simp only [pair,Nat.shiftLeft_eq];norm_num at *;omega

private theorem strip_first (a b j : Nat) (ha : a<2^32) :
    digit (a+(b <<< 32)) (j+2) = digit b j := by
  have e : (a+(b <<< 32))/2^32 = b := by rw [Nat.shiftLeft_eq];norm_num at *;omega
  simp only [digit,Nat.shiftRight_eq_div_pow,show 16*(j+2)=32+16*j by omega,pow_add,
    ←Nat.div_div_eq_div_mul,e]

private theorem keep_first (a b j : Nat) (ha : a<2^32) (hj : j<2) :
    digit (a+(b <<< 32)) j = digit a j := by
  interval_cases j <;> simp only [digit,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  all_goals norm_num [base] at * <;> omega

theorem words_digit (c : Nat → Nat) (start count : Nat)
    (hc : ∀ x,x<count → c (start+x)<2^32) (j e : Nat) (hj : j<count) (he : e<2) :
    digit (words c start count) (2*j+e) = digit (c (start+j)) e := by
  induction count generalizing j start with
  | zero => omega
  | succ t ih =>
    have h0 : c start < 2^32 := by simpa using hc 0 (by omega)
    cases j with
    | zero => simpa only [words_succ,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using keep_first (c start) (words c (start+1) t) e h0 he
    | succ j =>
      rw [words_succ,show 2*(j+1)+e=(2*j+e)+2 by omega,strip_first _ _ _ h0]
      have ht (x : Nat) (hx : x<t) : c (start+1+x)<2^32 := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hc (x+1) (by omega)
      simpa only [show start+(j+1)=start+1+j by omega] using ih (start+1) ht j (by omega) 

theorem words_join (c : Nat → Nat) :
    words c 0 4 + (words c 4 4 <<< 128) = words c 0 8 := by
  simp only [words_succ,words_zero,Nat.shiftLeft_eq,Nat.zero_mul,Nat.add_zero]
  norm_num <;> ring

private theorem pack_shift {n} (f : Fin n → Nat) (s : Nat) :
    pack f <<< s = pack (fun i => f i <<< s) := by
  simp only [Nat.shiftLeft_eq]
  rw [Nat.mul_comm (pack f),←pack_scale]
  apply congrArg (@pack n);funext i;exact Nat.mul_comm .. 

theorem words_pack {n} (f : Nat → Fin n → Nat) (start count : Nat) :
    words (fun j => pack (f j)) start count = pack (fun i => words (fun j => f j i) start count) := by
  induction count generalizing start with
  | zero => simp only [words_zero];exact (pack_zero n).symm
  | succ m ih => rw [words_succ,ih,pack_shift,←pack_add];apply congrArg (@pack n);funext i;rw [words_succ]

theorem words_small (c : Nat → Nat) (start count : Nat) (hc : ∀ x,x<count → c (start+x)<2^32) :
    words c start count < 2^(32*count) := by
  induction count generalizing start with
  | zero => simp [words_zero]
  | succ n ih =>
    have h0 : c start < 2^32 := by simpa using hc 0 (by omega)
    have ht (x : Nat) (hx : x<n) : c (start+1+x)<2^32 := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hc (x+1) (by omega)
    have h := ih (start+1) ht
    rw [words_succ,Nat.shiftLeft_eq,show 32*(n+1)=32+32*n by omega,pow_add]
    norm_num at *;omega

theorem axis_words {n} (m h : Nat) (ok : coordsOK (ops n) m h = true) :
    pair (m-h) (m+h) = pack (fun i : Fin n => pair (slot m i-slot h i) (slot m i+slot h i)) ∧
    ∀ i : Fin n,slot h i ≤ slot m i ∧ slot m i+slot h i < 65536 := by
  simp only [coordsOK,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨hm,hh⟩,hg⟩,hs⟩ := ok
  obtain ⟨pm,bm⟩ := fits_canonical hm (by decide)
  obtain ⟨ph,bh⟩ := fits_canonical hh (by decide)
  rw [pm,ph] at hg hs
  let mval := rawCells (n:=n) m
  let hval := rawCells (n:=n) h
  have cmp := ge_all mval hval (fun i => (bm i).trans (by decide)) (fun i => (bh i).trans (by decide)) hg
  rw [←pack_add] at hs
  have hv := (fits_pack (fun i => mval i+hval i) (fun i => by have := bm i;have := bh i;change slot m i+slot h i<radix;norm_num [radix] at *;omega) 16 (by decide)).mp hs
  constructor
  · conv_lhs => rw [pm,ph,←pack_sub _ _ cmp,←pack_add,pair,pack_shift,←pack_add]
    rfl
  · exact fun i => ⟨cmp i,hv i⟩

end PN4.Key
