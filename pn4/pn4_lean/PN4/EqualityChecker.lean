import PN4.EqualityStrict
import PN4.CertificateCover

namespace PN4.Certificate

def boxMid (b : Box) (j : Fin 8) := (mids b).getD j.val 0
def boxWidth (b : Box) (j : Fin 8) := (widths b).getD j.val 0
def boxRad (b : Box) := cSqrt (∑ j, (boxWidth b j)^2)
def readWeight (ws : List Weight) (i : Outcome) :=
  ws.getD (5*(idBasis i.1).val+i.2.val) ⟨0,0⟩

def BoundsOK (b : Box) : Prop := ∀ j : Fin 8,
  |boxMid b j| ≤ 16384 ∧ boxMid b j - boxWidth b j ≤ (b.getD j.val (0,0)).1 ∧
    (b.getD j.val (0,0)).2 ≤ boxMid b j + boxWidth b j

def WeightsOK (b : Box) (ws : List Weight) : Prop := ∀ i : Outcome,
  (readWeight ws i).index = grid (energyTick (boxMid b) i) (mticks (boxMid b)) ∧
  0 ≤ (readWeight ws i).value ∧ 5*(idBasis i.1).val+i.2.val < ws.length

instance (b : Box) : Decidable (BoundsOK b) := by unfold BoundsOK; infer_instance
instance (b : Box) (ws : List Weight) : Decidable (WeightsOK b ws) := by unfold WeightsOK; infer_instance

/-- Sound numerical strict-leaf criterion. Log-table proofs may be shared by
    many leaves and are supplied separately by membership for each used weight. -/
def strictCheck (b : Box) (ws : List Weight) : Bool :=
  decide (BoundsOK b ∧ WeightsOK b ws ∧ 0 ≤ boxRad b ∧
    ∑ j, (boxWidth b j)^2 ≤ (boxRad b)^2 ∧
    0 < lowerBox (boxMid b) (boxWidth b) (readWeight ws) (boxRad b))

theorem checked_lower {b : Box} {ws : List Weight} (hc : strictCheck b ws = true)
    (hl : ∀ w ∈ ws, logCalibrated w = true) (x : Fin 8 → ℝ) (hx : contains b x) :
    (lowerBox (boxMid b) (boxWidth b) (readWeight ws) (boxRad b) : ℝ) ≤
      gap (fun j => chart x j/16384) := by
  unfold strictCheck at hc
  have ⟨hmid,hidx,hr,hs,_⟩ := of_decide_eq_true hc
  let m := boxMid b
  let v (j : Fin 8) : ℝ := (x j-(m j:ℝ))/16384
  have hm (j) : |(m j:ℝ)| ≤ 16384 := by exact_mod_cast (hmid j).1
  have hv (j) : |v j| ≤ (boxWidth b j:ℝ)/16384 := by
    have l : (m j : ℝ) - (boxWidth b j:ℝ) ≤ ((b.getD j.val (0,0)).1 : ℝ) := by exact_mod_cast (hmid j).2.1
    have r : ((b.getD j.val (0,0)).2 : ℝ) ≤ (m j:ℝ)+(boxWidth b j:ℝ) := by exact_mod_cast (hmid j).2.2
    exact abs_le.mpr ⟨by dsimp [v];linarith [(hx j).1],by dsimp [v];linarith [(hx j).2]⟩
  have hw (i) : GoodWeight m (readWeight ws) i := by
    refine ⟨(hidx i).1,(hidx i).2.1,hl _ ?_⟩
    unfold readWeight
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (hidx i).2.2]
    exact List.getElem_mem ..
  have H := lowerBox_sound m (boxWidth b) (readWeight ws) (boxRad b) hm hw hr hs v hv
  have e : line (centerZ m) (displacement v) 1 = (fun j => chart x j/16384) := by
    funext j;fin_cases j <;> apply Complex.ext <;>
      norm_num [v,line,centerZ,chart,displacement,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring
  rw [e] at H
  exact H

attribute [local irreducible] PN4.S PN4.V5 PN4.normalized PN4.mass

theorem entropy_of_gap_pos (z : Vec) (h : 0 < gap z) : V5 < S (normalized z) := by
  have hn : 0 ≤ PN4.mass z := by unfold PN4.mass; exact Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (z j))
  have hl : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  unfold PN4.gap at h
  have positive : (0:ℝ) < S (normalized z) - V5 :=
    pos_of_mul_pos_right (a := PN4.mass z * Real.log 2) (b := S (normalized z)-V5) h (mul_nonneg hn hl)
  exact sub_pos.mp positive

theorem strictCheck_sound {b : Box} {ws : List Weight} (hc : strictCheck b ws = true)
    (hl : ∀ w ∈ ws, logCalibrated w = true) (x : Fin 8 → ℝ) (hx : contains b x) :
    V5 < S (normalized (fun j => chart x j/16384)) := by
  apply entropy_of_gap_pos (fun j => chart x j/16384)
  apply lt_of_lt_of_le _ (checked_lower hc hl x hx)
  have hp : 0 < lowerBox (boxMid b) (boxWidth b) (readWeight ws) (boxRad b) :=
    (of_decide_eq_true hc).2.2.2.2
  exact Rat.cast_pos.mpr hp

end PN4.Certificate



