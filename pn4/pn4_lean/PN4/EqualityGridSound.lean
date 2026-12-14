import PN4.EqualityGridCore
import PN4.EqualityFastSound

namespace PN4.StrictFast
open PN4.Certificate

private theorem enumeration : ∀ i : Index, indices[atIndex i]? = some i := by decide +kernel

private theorem at_lt : ∀ i : Index, atIndex i < 30 := by decide +kernel

private theorem projection (lookup : Nat → Int) (b : Box) (i : Index) :
    ((gridRows lookup b).map Prod.fst).getD (atIndex i) ⟨0,0⟩ =
      (readGrid lookup (List.ofFn (mid b)) (tickNorm (mid b)) i).1 := by
  simp [gridRows,List.getD_eq_getElem?_getD,List.getElem?_map,enumeration]

private theorem rows_exact (lookup : Nat → Int) (b : Box) :
    indices.map (reading (List.ofFn (mid b)) (tickNorm (mid b)) ((gridRows lookup b).map Prod.fst)) =
      (gridRows lookup b).map Prod.snd := by
  conv_rhs => rw [gridRows,List.map_map]
  apply List.map_congr_left
  intro i _
  change reading _ _ ((gridRows lookup b).map Prod.fst) i = (readGrid lookup _ _ i).2
  unfold reading
  dsimp only
  rw [projection]
  have hlen : ((gridRows lookup b).map Prod.fst).length = 30 := by
    simp only [gridRows,List.length_map]; decide +kernel
  simp [readGrid,hlen,at_lt]

theorem gridCheck_eq (lookup : Nat → Int) (b : Box) :
    gridCheck lookup b = check b ((gridRows lookup b).map Prod.fst) := by
  unfold gridCheck check
  dsimp only
  have e := rows_exact lookup b
  unfold tickNorm at e ⊢
  rw [e]

private theorem extracted_calibration (lookup : Nat → Int)
    (hl : ∀ k : Nat, 1 ≤ k → k ≤ 262144 → logCalibrated ⟨k,lookup k⟩ = true)
    (b : Box) (w) (hw : w ∈ (gridRows lookup b).map Prod.fst) : logCalibrated w = true := by
  simp only [gridRows,List.mem_map] at hw
  obtain ⟨_,⟨i,_,rfl⟩,rfl⟩ := hw
  unfold readGrid
  dsimp only
  generalize up _ _ = t
  let k := min K (max 1 t)
  have h₁ : 1 ≤ k := le_min (by decide) (le_max_left ..)
  have h₂ : k ≤ 262144 := min_le_left .. 
  have eq : (k.toNat : Int) = k := Int.toNat_of_nonneg (by omega)
  have h := hl k.toNat (by omega) (by omega)
  rw [eq] at h
  exact h

attribute [local irreducible] PN4.S PN4.normalized PN4.V5 PN4.mass

theorem gridCheck_sound (lookup : Nat → Int)
    (hl : ∀ k : Nat, 1 ≤ k → k ≤ 262144 → logCalibrated ⟨k,lookup k⟩ = true)
    {b : Box} (h : gridCheck lookup b = true) {x : Fin 8 → ℝ} (hx : contains b x) :
    V5 < S (normalized (fun j => chart x j/16384)) :=
  check_sound ((gridCheck_eq lookup b) ▸ h) (extracted_calibration lookup hl b) hx

end PN4.StrictFast

