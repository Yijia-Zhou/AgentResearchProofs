import PN4.EqualityFastCore
import PN4.EqualityInteger

namespace PN4.StrictFast
open PN4.Certificate

private theorem sum8 (f : Fin 8 → Int) : isum indices8 f = ∑ j, f j := by
  simp [isum,indices8, Fin.sum_univ_succ]

private theorem sumI (f : Index → Int) : isum indices f = ∑ i, f i := by
  simp [isum,indices,indices5,Fin.sum_univ_succ,Fintype.sum_prod_type,Fintype.sum_option,List.ofFn_succ]
  abel

private theorem all8 (f : Fin 8 → Bool) : indices8.all f = true ↔ ∀ j, f j = true := by
  have h : ∀ j : Fin 8, j ∈ indices8 := by decide +kernel
  exact ⟨fun H j => List.all_eq_true.mp H j (h j), fun H => List.all_eq_true.mpr (fun j _ => H j)⟩

private theorem allI (f : Index → Bool) : indices.all f = true ↔ ∀ i, f i = true := by
  simp only [List.all_eq_true]
  have h : ∀ i : Index, i ∈ indices := by decide +kernel
  exact ⟨fun H i => H i (h i),fun H i _ => H i⟩

private theorem reading_eq (b : Box) (ws : List Weight) (i : Index) :
    reading (List.ofFn (boxMid b)) (mticks (boxMid b)) ws i =
      ⟨(readWeight ws i).value, (readWeight ws i).value*(energyTick (boxMid b) i-14),
      fun j => (readWeight ws i).value*dirTick (boxMid b) i j,
      ((readWeight ws i).index == grid (energyTick (boxMid b) i) (mticks (boxMid b)) &&
      0 ≤ (readWeight ws i).value && 5*(idBasis i.1).val+i.2.val < ws.length)⟩ := by
  rcases i with ⟨bi,k⟩; cases bi <;> rfl

private theorem isum_map {α β} (l : List α) (g : α → β) (f : β → Int) :
    isum (l.map g) f = isum l (fun i => f (g i)) := by simp [isum, Function.comp_def]

theorem check_eq (b : Box) (ws : List Weight) : check b ws = strictIntegerCheck b ws := by
  have nn : 268435456+isum indices8 (fun j => (mid b j)^2) = mticks (boxMid b) := by rw [sum8]; rfl
  have hm (j : Fin 8) : mid b j = boxMid b j := rfl
  have hw (j : Fin 8) : width b j = boxWidth b j := rfl
  unfold check strictIntegerCheck
  dsimp only
  rw [Bool.eq_iff_iff,nn]
  simp only [show mid b = boxMid b by rfl,show width b = boxWidth b by rfl,sum8,
    isum_map,sumI,reading_eq,Bool.and_eq_true, decide_eq_true_eq,all8,List.all_map]
  simp only [Function.comp_def,reading_eq,allI,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  simp only [BoundsOK,WeightsOK,boxRad,boxNumerator,sumDir,sumEnergy,errNumerator,gradNumerator,mag,Int.natCast_natAbs]
  simp only [and_assoc]

attribute [local irreducible] PN4.S PN4.normalized PN4.V5 PN4.mass

theorem check_sound {b : Box} {ws : List Weight} (h : check b ws = true)
    (hl : ∀ w ∈ ws, logCalibrated w = true) {x : Fin 8 → ℝ} (hx : contains b x) :
    V5 < S (normalized (fun j => chart x j /16384)) := by
  rw [check_eq,strictIntegerCheck_eq] at h
  exact strictCheck_sound h hl x hx

end PN4.StrictFast


