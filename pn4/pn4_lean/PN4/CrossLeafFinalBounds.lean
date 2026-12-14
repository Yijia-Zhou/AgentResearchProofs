import PN4.StrictFinish
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

namespace PN4.CrossLeaf.Full
open PN4.Certificate

/-- Scalar quantity compared, after the 30 weighted readings have been accumulated. -/
def exactG (m d : Int) : Int := 16384*d-238453079*m*1048576
def exactErr (w : Int) : Int := 16384*(4*w+1048576)
def exactPenalty (m h d : Fin 8 → Int) (w : Int) : Int :=
  ∑ j, (|exactG (m j) (d j)|+exactErr w)*h j
def exactMargin (n hh rad e pen : Int) : Int :=
  6*(268435456*e-238453079*n*1048576-2*pen-13*1048576*33554432*hh)-
    1048576*33554432*16384*rad

theorem error_limit {w : Int} (hw₀ : 0 ≤ w) (hw : w ≤ 2^29) :
    0 ≤ exactErr w ∧ exactErr w ≤ 2^46 := by
  unfold exactErr
  norm_num at *
  omega

theorem gradient_limit {m d w : Int} (hm : |m| ≤ 16384) (hw : w ≤ 2^29)
    (hd : |d| ≤ 2^30*w) : |exactG m d| ≤ 2^74 := by
  unfold exactG
  rw [abs_le] at hm hd ⊢
  norm_num at *
  omega

theorem penalty_limits (m h d : Fin 8 → Int) (w : Int) (hw₀ : 0 ≤ w) (hw : w ≤ 2^29)
    (hm : ∀ j, |m j| ≤ 16384) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ 16384)
    (hd : ∀ j, |d j| ≤ 2^30*w) :
    0 ≤ exactPenalty m h d w ∧ exactPenalty m h d w ≤ 8*((2:ℤ)^74+2^46)*16384 := by
  obtain ⟨he₀,he⟩ := error_limit hw₀ hw
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (add_nonneg (abs_nonneg _) he₀) (hh j).1
  · calc
      exactPenalty m h d w ≤ ∑ _j : Fin 8, ((2:ℤ)^74+2^46)*16384 :=
        Finset.sum_le_sum fun j _ => mul_le_mul (add_le_add (gradient_limit (hm j) hw (hd j)) he)
          (hh j).2 (hh j).1 (by norm_num)
      _ = _ := by norm_num

/-- The signed range margin is checked here before any interpretation of bit 95. -/
theorem margin_signed_range {n hh rad w rawE : Int} (m h d : Fin 8 → Int)
    (hn : 0 ≤ n ∧ n ≤ 2^32) (hhs : 0 ≤ hh ∧ hh ≤ 2^32)
    (hr : 0 ≤ rad ∧ rad ≤ 2^17) (hw : 0 ≤ w ∧ w ≤ 2^29) (he : 0 ≤ rawE ∧ rawE ≤ 2^61)
    (hm : ∀ j, |m j| ≤ 16384) (hhw : ∀ j, 0 ≤ h j ∧ h j ≤ 16384)
    (hd : ∀ j, |d j| ≤ 2^30*w) :
    |exactMargin n hh rad (rawE-14*w) (exactPenalty m h d w)| < 2^95 := by
  have H := penalty_limits m h d w hw.1 hw.2 hm hhw hd
  unfold exactMargin
  rw [abs_lt]
  norm_num at H hn hhs hr hw he ⊢
  omega

/-- The radius witness is characterized by two integer square inequalities.
Zero is valid exactly when every half-width is zero. -/
theorem ceil_root_unique (hh rad : Nat) (upper : hh ≤ rad^2)
    (lower : 0 < rad → (rad-1)^2 < hh) : cSqrt (hh:Int) = rad := by
  cases rad with
  | zero =>
    have hz : hh=0 := by simpa using upper
    subst hh
    decide
  | succ r =>
    by_cases h : hh=(r+1)^2
    · subst hh
      simp only [cSqrt,Int.toNat_natCast,Nat.sqrt_eq',←pow_two,ite_true]
    · have less : hh < (r+1)^2 := lt_of_le_of_ne upper h
      have greater : r^2 < hh := by simpa using lower (Nat.succ_pos r)
      have root := (Nat.eq_sqrt'.2 ⟨greater.le,less⟩).symm
      have neq : r*r ≠ hh := by simpa [pow_two] using greater.ne
      simp [cSqrt,root,neq]

/-- Unpack the already-existing scalar checker without changing its arithmetic. -/
theorem finish_of_margin (b : Box) (W E : Int) (D : Fin 8 → Int)
    (rad : Int) (geometry : ∀ j, mag (StrictFast.mid b j) ≤ 16384 ∧
      StrictFast.mid b j-StrictFast.width b j ≤ (b.getD j.val (0,0)).1 ∧
      (b.getD j.val (0,0)).2 ≤ StrictFast.mid b j+StrictFast.width b j)
    (rad_eq : cSqrt (∑ j, (StrictFast.width b j)^2) = rad) (hr : 0 ≤ rad)
    (hr₂ : ∑ j, (StrictFast.width b j)^2 ≤ rad^2)
    (pos : 0 < exactMargin (StrictFast.tickNorm (StrictFast.mid b))
      (∑ j, (StrictFast.width b j)^2) rad E (exactPenalty (StrictFast.mid b) (StrictFast.width b) D W)) :
    StrictFinish.finish b W E D true = true := by
  have L (f : Fin 8 → Int) : StrictFast.isum StrictFast.indices8 f = ∑ j, f j := by
    simp only [StrictFast.isum,StrictFast.indices8,List.map_ofFn,List.sum_ofFn,Function.comp_def,id_eq]
  have hb : StrictFast.indices8.all (fun j => mag (StrictFast.mid b j) ≤ 16384 &&
      StrictFast.mid b j-StrictFast.width b j ≤ (b.getD j.val (0,0)).1 &&
      (b.getD j.val (0,0)).2 ≤ StrictFast.mid b j+StrictFast.width b j) = true := by
    apply List.all_eq_true.mpr
    intro j _
    simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using geometry j
  unfold StrictFinish.finish
  simp only [L,rad_eq,hb,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨hr,hr₂⟩,?_⟩
  simpa [exactMargin,exactPenalty,exactG,exactErr,mag] using pos

end PN4.CrossLeaf.Full
