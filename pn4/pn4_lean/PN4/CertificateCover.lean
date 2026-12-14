import PN4.CertificateGeometry

namespace PN4.Certificate
noncomputable section

private theorem half_at (b : Box) (j : Fin 8) (dir : Bool) (h : b.length = 8) :
    (half b j.val dir).getD j.val (0,0) =
    let p := b.getD j.val (0,0)
    let mid := (p.1+p.2)/2
    if dir then (mid,p.2) else (p.1,mid) := by
  have hj : j.val < b.length := by simpa [h] using j.isLt
  simp [half,List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

private theorem half_other (b : Box) (j i : Fin 8) (dir : Bool) (h : j ≠ i) :
    (half b j.val dir).getD i.val (0,0) = b.getD i.val (0,0) := by
  have hv : j.val ≠ i.val := fun e => h (Fin.ext e)
  simp [half,List.getD_eq_getElem?_getD, List.getElem?_modify_ne _ _ hv]

/-- The closed children made by the integer checker cover the whole real parent. -/
theorem closed_split {b : Box} (hb : b.length = 8) (j : Fin 8) {x : Fin 8 → ℝ}
    (hx : contains b x) :
    contains (half b j false) x ∨ contains (half b j true) x := by
  let p := b.getD j.val (0,0)
  let mid : Int := (p.1+p.2)/2
  by_cases hl : x j ≤ (mid:ℝ)
  · left
    intro i
    by_cases hi : j = i
    · subst i
      rw [half_at _ _ _ hb]
      exact ⟨(hx j).1,hl⟩
    · rw [half_other _ _ _ _ hi]
      exact hx i
  · right
    intro i
    by_cases hi : j = i
    · subst i
      rw [half_at _ _ _ hb]
      exact ⟨(le_of_not_ge hl),(hx j).2⟩
    · rw [half_other _ _ _ _ hi]
      exact hx i

/-- Terminal membership records the precise geometric child box for every step. -/
inductive Reaches (x : Fin 8 → ℝ) : Box → Tree → Box → Tree → Prop where
  | strict {b w m} (h : contains b x) : Reaches x b (.strict w m) b (.strict w m)
  | cap {b row m} (h : contains b x) : Reaches x b (.cap row m) b (.cap row m)
  | domain {b r m} (h : contains b x) : Reaches x b (.domain r m) b (.domain r m)
  | left {b j l r c leaf} (h : Reaches x (half b j false) l c leaf) :
      Reaches x b (.split j l r) c leaf
  | right {b j l r c leaf} (h : Reaches x (half b j true) r c leaf) :
      Reaches x b (.split j l r) c leaf

/-- If every integer check succeeds, each real point is located in an actual
terminal of the input tree and that terminal passes its own integer predicate. -/
theorem accepted_cover {rows : List Row} {b : Box} {tree : Tree} (hb : b.length = 8)
    (h : accepted rows b tree = true) {x : Fin 8 → ℝ} (hx : contains b x) :
    ∃ c leaf, Reaches x b tree c leaf ∧ accepted rows c leaf = true := by
  induction tree generalizing b with
  | strict w m => exact ⟨b,_,.strict hx,h⟩
  | cap row m => exact ⟨b,_,.cap hx,h⟩
  | domain r m => exact ⟨b,_,.domain hx,h⟩
  | split j l r ihl ihr =>
    simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain hl | hr := closed_split hb ⟨j,h.1.1.1.1⟩ hx
    · obtain ⟨c,leaf,hp,ha⟩ := ihl (by simpa [half] using hb) h.1.2 hl
      exact ⟨c,leaf,.left hp,ha⟩
    · obtain ⟨c,leaf,hp,ha⟩ := ihr (by simpa [half] using hb) h.2 hr
      exact ⟨c,leaf,.right hp,ha⟩

#print axioms accepted_cover
end
end PN4.Certificate
