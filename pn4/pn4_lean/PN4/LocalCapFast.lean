import PN4.LocalCapInteger

namespace PN4.Local.CapBoxes
open PN4.Certificate

abbrev RawBox := Fin 8 → Int × Int
def sums (p : RawBox) (i : Fin 8) := (p i).1+(p i).2
def diffs (p : RawBox) (i : Fin 8) := (p i).2-(p i).1
def mins (p : RawBox) (i : Fin 8) := max 0 (max (p i).1 (-(p i).2))
def xx (p : RawBox) : I5 → Int := ![32768,sums p 0,sums p 2,sums p 4,sums p 6]
def yy (p : RawBox) : I5 → Int := ![0,sums p 1,sums p 3,sums p 5,sums p 7]
def R (r : IntRow) (p : RawBox) := ∑ i, ((r i).1*xx p i+(r i).2*yy p i)
def Im (r : IntRow) (p : RawBox) := ∑ i, ((r i).1*yy p i-(r i).2*xx p i)
def err (p : RawBox) := ∑ i, 10*(|xx p i| + |yy p i|)
def lowerI (r : IntRow) (p : RawBox) := (max 0 (|R r p|-err p))^2 + (max 0 (|Im r p|-err p))^2
def mainSq (p : RawBox) := 32768^2 + ∑ i,(sums p i)^2
def widthSq (p : RawBox) := ∑ i,(diffs p i)^2
def minSq (p : RawBox) := 16384^2 + ∑ i,(mins p i)^2

def fast (r : IntRow) (p : RawBox) (u h : Nat) : Bool := decide (
    (mainSq p * 1000000000^2 - lowerI r p)*1024 ≤ (u:Int)^2*1000000000^2 ∧
    widthSq p*1024 ≤ (h:Int)^2 ∧ 90*(u+h:Int)^2 ≤ 4096*minSq p)

private theorem getBox (p : RawBox) (i : Fin 8) : (List.ofFn p).getD i.val (0,0) = p i := by
  fin_cases i <;> rfl
private theorem half_forms (p : RawBox) (i : Fin 8) :
    2*mid (List.ofFn p) i = (sums p i:ℚ) ∧ 2*halfWidth (List.ofFn p) i = (diffs p i:ℚ) ∧
    near (List.ofFn p) i = (mins p i:ℚ) := by
  simp only [mid,halfWidth,near,lo,hi,getBox,sums,diffs,mins]
  push_cast
  constructor
  · ring
  exact ⟨by ring,rfl⟩

private theorem xs_form (p : RawBox) (i : I5) : 2*xr (List.ofFn p) i = (xx p i:ℚ) ∧
    2*xi (List.ofFn p) i = (yy p i:ℚ) := by
  fin_cases i
  · norm_num [xr,xi,xx,yy]
  all_goals exact ⟨(half_forms p _).1,(half_forms p _).1⟩

theorem fast_spec {r p u h} (hd : fast r p u h = true) : intCheck r (List.ofFn p) u h = true := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true hd
  let B := List.ofFn p
  have hR : (R r p:ℚ) = 2*dotR r B := by
    simp only [R,dotR,Int.cast_sum,Int.cast_add,Int.cast_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [←(xs_form p i).1, ←(xs_form p i).2]
    ring
  have hI : (Im r p:ℚ) = 2*dotI r B := by
    simp only [Im,dotI,Int.cast_sum,Int.cast_sub,Int.cast_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [←(xs_form p i).1, ←(xs_form p i).2]
    ring
  have hE : (err p:ℚ) = 2*dotError B := by
    simp only [err,dotError,Int.cast_sum,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_abs,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    rw [←(xs_form p i).1, ←(xs_form p i).2, abs_mul,abs_mul]
    norm_num only [abs_of_pos (by norm_num : (0:ℚ)<2)]
    dsimp only [B]
    ring
  have hL : (lowerI r p:ℚ) = (4*1000000000^2)*lowerProj r B := by
    simp only [lowerI,Int.cast_add,Int.cast_pow,Int.cast_max,Int.cast_zero,Int.cast_sub,Int.cast_abs,hR,hI,hE,abs_mul]
    norm_num only [abs_of_pos (by norm_num : (0:ℚ)<2)]
    rw [show (2:ℚ)*|dotR r B|-2*dotError B = 2*(|dotR r B|-dotError B) by ring,
      show (2:ℚ)*|dotI r B|-2*dotError B = 2*(|dotI r B|-dotError B) by ring]
    have hh (a : ℚ) : max 0 (2*a) = 2*max 0 a := by by_cases h: 0 ≤ a <;> simp [h,max_def] <;> split_ifs <;> linarith
    rw [hh,hh]
    unfold lowerProj scale
    ring
  have hM : (mainSq p:ℚ) = 4*massQ (mid B) := by
    simp only [mainSq,massQ,Int.cast_sum,Int.cast_add,Int.cast_pow,Int.cast_ofNat,mul_add,Finset.mul_sum]
    congr 1
    · norm_num
    apply Finset.sum_congr rfl;intro i _
    rw [←(half_forms p i).1];ring
  have hW : (widthSq p:ℚ) = 4*(∑ i,(halfWidth B i)^2) := by
    simp only [widthSq,Int.cast_sum,Int.cast_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    rw [←(half_forms p i).2.1];ring
  have hN : (minSq p:ℚ) = massQ (near B) := by
    simp only [minSq,massQ,B,Int.cast_add,Int.cast_sum,Int.cast_pow,Int.cast_ofNat]
    congr 1
    apply Finset.sum_congr rfl;intro i _
    rw [(half_forms p i).2.2]
  have a' := (Int.cast_le (R:=ℚ)).2 a
  have b' := (Int.cast_le (R:=ℚ)).2 b
  have c' := (Int.cast_le (R:=ℚ)).2 c
  push_cast at a' b' c'
  rw [hM,hL] at a'
  rw [hW] at b'
  rw [hN] at c'
  apply decide_eq_true
  change massQ (mid B)-lowerProj r B ≤ ((u:ℚ)/64)^2 ∧
    (∑ i,(halfWidth B i)^2) ≤ ((h:ℚ)/64)^2 ∧ 90*((u:ℚ)/64+h/64)^2 ≤ massQ (near B)
  constructor
  · linarith only [a']
  constructor <;> linarith only [b',c']

/-- Packed cap witness: 8-bit centre key, two 24-bit upper radii, then
sixteen 16-bit endpoints biased by 32768. Higher bits retain the source offset. -/
def field (p start bits : Nat) := (p >>> start) % (2^bits)
def packedRow (p : Nat) := field p 0 8
def packedU (p : Nat) := field p 8 24
def packedH (p : Nat) := field p 32 24
def packedBox (p : Nat) : RawBox := fun i =>
  ((field p (56+32*i.val) 16:Int)-32768,(field p (72+32*i.val) 16:Int)-32768)
def verify (rows : Nat → IntRow) (p : Nat) : Bool :=
  fast (rows (packedRow p)) (packedBox p) (packedU p) (packedH p)

theorem verified_sound {rows : Nat → IntRow} {labels : Nat → PN4.Equality.Label}
    (ht : ∀ i, calibrated (labels i) (rows i) = true) {p : Nat} (ok : verify rows p = true)
    {x : Fin 8 → ℝ} (hx : contains (List.ofFn (packedBox p)) x) :
    let l := labels (packedRow p)
    0 ≤ 1-overlap (ray l) x ∧ 1-overlap (ray l) x ≤ 1/90 :=
  intCheck_sound (ht _) (fast_spec ok) hx

end PN4.Local.CapBoxes



