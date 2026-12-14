import PN4.CrossLeafShape
namespace PN4.CrossLeaf.Full
open PN4.Certificate
/-- Valid integer endpoint rectangles from the source tree have exact integer
    midpoints, and every coordinate is in the outer root's tick range. -/
def MidpointExact (b : Box) : Prop := b.length = 8 ∧ ∀ j : Fin 8,
  let p := b.getD j.val (0,0)
  (-16384:Int) ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 16384 ∧ (p.2-p.1)%2 = 0

private theorem mid_width_facts {b : Box} (hb : MidpointExact b) (j : Fin 8) :
    let p := b.getD j.val (0,0)
    let m := StrictFast.mid b j
    let h := StrictFast.width b j
    (-16384:Int)≤m ∧ m≤16384 ∧ 0≤h ∧ h≤16384 ∧ m-h=p.1 ∧ m+h=p.2 := by
  have hj : j.val < b.length := hb.1.symm ▸ j.isLt
  have h := hb.2 j
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj,
    Option.map_some,Option.getD_some,StrictFast.mid,StrictFast.width,Certificate.mids,Certificate.widths,
    Function.comp_apply] at h ⊢ <;> omega

theorem atBox_encode {n : Nat} (boxes : Fin n → Box) (hb : ∀ i, MidpointExact (boxes i)) (i : Fin n) :
    atBox n (midColumns boxes) (widthColumns boxes) i = boxes i := by
  have hm (j : Fin 8) : atMid (midColumns boxes) i.val j = StrictFast.mid (boxes i) j := by
    have hr (v : Fin n) : (StrictFast.mid (boxes v) j+16384).toNat < radix := by
      have h := mid_width_facts (hb v) j; unfold radix;omega
    have h := mid_width_facts (hb i) j
    simp only [atMid,midColumns,List.getD_eq_getElem?_getD,List.getElem?_ofFn,j.isLt,dif_pos,
      Option.getD_some,slot_pack _ hr,dif_pos i.isLt]
    omega
  have hh (j : Fin 8) : atWidth (widthColumns boxes) i.val j = StrictFast.width (boxes i) j := by
    have hr (v : Fin n) : (StrictFast.width (boxes v) j).toNat < radix := by
      have h := mid_width_facts (hb v) j; unfold radix;omega
    have h := mid_width_facts (hb i) j
    simp only [atWidth,widthColumns,List.getD_eq_getElem?_getD,List.getElem?_ofFn,j.isLt,dif_pos,
      Option.getD_some,slot_pack _ hr,dif_pos i.isLt]
    omega
  apply List.ext_getElem
  · rw [atBox_length,(hb i).1]
  · intro j h₁ h₂
    have hj : j<8 := by simpa using h₁
    let v : Fin 8 := ⟨j,hj⟩
    have H := (mid_width_facts (hb i) v).2.2.2.2
    change _ = (boxes i)[j]
    simp only [atBox,List.getElem_ofFn,hm,hh]
    have hp : (boxes i).getD j (0,0) = (boxes i)[j] := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h₂]
    exact Prod.ext (H.1.trans (congrArg Prod.fst hp)) (H.2.trans (congrArg Prod.snd hp))


end PN4.CrossLeaf.Full


