import PN4.StrictWideTotals
import PN4.StrictFinish

namespace PN4.StrictWide
open PN4.Certificate Finset

private theorem word_lt {n} (f : Fin n → Nat) (h : ∀ j, f j < radix) : word f < radix^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have h' := ih (fun i => f i.succ) (fun i => h i.succ)
    rw [word, pow_succ']
    have hb := h 0
    unfold radix at *;omega

private theorem isum_map_read {α β γ} (xs : List α) (f : α → β) (g : β→γ) (v : γ→Int) :
    StrictFast.isum ((xs.map f).map g) v = (xs.map (fun x => v (g (f x)))).sum := by
  simp [StrictFast.isum,Function.comp_def]

private theorem read_model (lookup : Nat → Int) (m : Fin 8 → Int) (k : Fin 30) :
    (StrictFast.readGrid lookup (List.ofFn m) (StrictFast.tickNorm m) (sourceIndex k)).2 =
      ⟨weight lookup m k,weight lookup m k * (energy m k - 14),
       fun j => weight lookup m k * slope m k j, 0 ≤ weight lookup m k⟩ := by
  simp only [StrictFast.readGrid,index_spec]; rfl

private theorem sum_model (lookup : Nat → Int) (b : Box) (v : StrictFast.Reading → Int) :
    StrictFast.isum ((StrictFast.gridRows lookup b).map Prod.snd) v =
      ∑ k : Fin 30, v ⟨weight lookup (StrictFast.mid b) k,
        weight lookup (StrictFast.mid b) k * (energy (StrictFast.mid b) k -14),
        fun j => weight lookup (StrictFast.mid b) k * slope (StrictFast.mid b) k j,
        0 ≤ weight lookup (StrictFast.mid b) k⟩ := by
  rw [StrictFast.gridRows,isum_map_read]
  rw [all_indices,List.map_ofFn,List.sum_ofFn]
  apply sum_congr rfl;intro k _
  exact congrArg v (read_model lookup (StrictFast.mid b) k)

private theorem all_model (lookup : Nat → Int) (hw : ∀ k, 0 ≤ lookup k ∧ lookup k<2^24) (b : Box) :
    ((StrictFast.gridRows lookup b).map Prod.snd).all StrictFast.Reading.ok = true := by
  simp only [StrictFast.gridRows,all_indices,List.all_eq_true,List.mem_map]
  rintro r ⟨_,⟨i,hi,rfl⟩,rfl⟩
  obtain ⟨k,rfl⟩ : ∃ k, sourceIndex k=i := by simpa only [List.mem_ofFn] using hi
  rw [read_model]
  exact decide_eq_true (hw _).1

def geom (b : Box) : Bool := StrictFast.indices8.all fun j =>
  mag (StrictFast.mid b j) ≤ 16384 &&
  StrictFast.mid b j-StrictFast.width b j ≤ (b.getD j.val (0,0)).1 &&
  (b.getD j.val (0,0)).2 ≤ StrictFast.mid b j+StrictFast.width b j

private theorem mid_bounded {b : Box} (hb : geom b = true) (j : Fin 8) :
    |StrictFast.mid b j| ≤ 16384 := by
  have mem : ∀ i : Fin 8, i ∈ StrictFast.indices8 := by decide +kernel
  have hj := List.all_eq_true.mp hb j (mem j)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hj
  simpa only [mag,Int.natCast_natAbs] using hj.1.1

private theorem high_digit {n} (f : Fin (n+1) → Nat) (h : ∀ j, f j < radix) :
    word f >>> (64*n) = f ⟨n,by omega⟩ := by
  have hh := limb_word f h n
  rw [dif_pos (by omega)] at hh
  have lt : word f >>> (64*n) < radix := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    exact (word_lt f h).trans_eq (by rw [pow_succ'];rfl)
  unfold limb at hh
  rw [Nat.mod_eq_of_lt lt] at hh
  exact hh

attribute [local irreducible] weight energy slope word amplitudeWord rowFields sumFields

theorem check_eq_grid (lookup : Nat → Int) (hw : ∀ i, 0 ≤ lookup i ∧ lookup i < 2^24) (b : Box) :
    check lookup b = StrictFast.gridCheck lookup b := by
  let m := StrictFast.mid b
  let h := StrictFast.width b
  let f := sumFields lookup m
  let w := ∑ k, weight lookup m k
  let e := ∑ k, weight lookup m k * energy m k
  let g := fun j => ∑ k, weight lookup m k * slope m k j
  by_cases hb : geom b = true
  · have hm := mid_bounded hb
    have ha := allTotals lookup hw m hm
    have hcw : (((word f >>> 512)%radix : Nat):Int) = w := by
      change ((limb (word f) 8 : Nat):Int) = w
      rw [limb_word f (sumFields_lt lookup hw m hm),dif_pos (by decide)]
      exact sumFields_weight lookup hw m
    have hce : ((word f >>>576 : Nat):Int) = e := by
      rw [show 576 = 64*9 by decide, high_digit f (sumFields_lt lookup hw m hm)]
      exact sumFields_energy lookup hw m hm
    have hcg (j : Fin 8) : ((((word f >>>(64*j.val))%radix : Nat):Int)-w*4294967296) = g j := by
      change (limb (word f) j.val : Int)-w*4294967296 = g j
      rw [limb_word f (sumFields_lt lookup hw m hm),dif_pos (by omega)]
      have hh := sumFields_dir lookup hw m hm j
      dsimp only [w,g]
      linarith only [hh]
    have he : (∑ k, weight lookup m k * (energy m k - 14)) = e-14*w := by
      simp [e,w,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_comm]
    have hp : check lookup b =
        StrictFinish.finish b w (e-14*w) g true := by
      unfold check StrictFinish.finish
      unfold geom at hb
      dsimp only
      simp only [hb,Bool.true_and,Bool.not_true,ha]
      change _ = _
      simp only [hcw,hce,hcg]
      rfl
    rw [hp,StrictFinish.gridCheck_eq_finish,all_model lookup hw b]
    simp only [sum_model]
    rw [he]
  · have hn : geom b = false := Bool.eq_false_of_not_eq_true hb
    unfold check StrictFast.gridCheck
    dsimp only
    unfold geom at hn
    simp only [hn,Bool.false_and,Bool.not_false]
    rfl
attribute [local irreducible] PN4.S PN4.mass PN4.normalized PN4.V5

theorem check_sound (lookup : Nat → Int) (hv : ∀ i, 0 ≤ lookup i ∧ lookup i < 2^24)
    (hl : ∀ k : Nat, 1 ≤ k → k ≤ 262144 → logCalibrated ⟨k,lookup k⟩=true)
    {b : Box} (h : check lookup b = true) {x : Fin 8 → ℝ} (hx : contains b x) :
    V5 < S (normalized (fun j => chart x j/16384)) :=
  StrictFast.gridCheck_sound lookup hl ((check_eq_grid lookup hv b) ▸ h) hx

end PN4.StrictWide


