import PN4.CrossLeafAtBoxFinish

namespace PN4.CrossLeaf.Full
open PN4.Certificate
set_option maxHeartbeats 700000

/-- Shared expressions of the executable, named here to keep proofs independent
of the number of lanes and avoid unfolding its large row list. -/
def centerWords (b : Batch) := b.mids.map (fun x => sub (ops b.lanes) x (16384*(ops b.lanes).one))
def normWord (b : Batch) := 268435456*(ops b.lanes).one + ((centerWords b).map
  (fun z => square (ops b.lanes) (absolute (ops b.lanes) z) 15)).sum
def widthWord (b : Batch) := (b.widths.map (fun z => square (ops b.lanes) z 15)).sum
def signedMids (b : Batch) := (16384*((ops b.lanes).one:Int)) ::
  b.mids.map (fun x : Nat => (x:Int)-16384*((ops b.lanes).one:Int))
def shapeGuard (b : Batch) := b.lanes>0 && b.mids.length==8 && b.widths.length==8
def coordGuard (p : Ops) (bits cap : Nat) (x : Nat) := fits p x bits && ge p (cap*p.one) x == p.one
def radiusUpper (b : Batch) :=
  let p := ops b.lanes
  fits p b.radius 17 && ge p (square p b.radius 17) (widthWord b) == p.one
def radiusLower (b : Batch) :=
  let p := ops b.lanes
  let nz := ge p b.radius p.one
  ge p (square p (b.radius-nz) 17) (widthWord b) == p.one-nz
def rowsOf (getWeight : Ops → Nat → Nat → Nat) (checkIndex : Bool) (b : Batch) :=
  readRows getWeight checkIndex (ops b.lanes) (signedMids b) (normWord b)
    Samples.rows b.indices b.weights ⟨0,0,List.replicate 8 0⟩

theorem runBatch_parts (getWeight : Ops → Nat → Nat → Nat) (checkIndex : Bool) (b : Batch)
    (ok : runBatch getWeight checkIndex b = true) :
    shapeGuard b = true ∧ b.mids.all (coordGuard (ops b.lanes) 16 32768) = true ∧
    b.widths.all (coordGuard (ops b.lanes) 15 16384) = true ∧ radiusUpper b = true ∧
    radiusLower b = true ∧ ∃ s, rowsOf getWeight checkIndex b = some s ∧
      finishPacked (ops b.lanes) (centerWords b) b.widths (normWord b) (widthWord b) b.radius s = true := by
  generalize hl : shapeGuard b = len
  generalize hm : b.mids.all (coordGuard (ops b.lanes) 16 32768) = mg
  generalize hh : b.widths.all (coordGuard (ops b.lanes) 15 16384) = hg
  generalize hu : radiusUpper b = ub
  generalize hd : radiusLower b = lb
  generalize hr : rowsOf getWeight checkIndex b = rows
  unfold shapeGuard at hl
  unfold coordGuard at hm hh
  unfold radiusUpper widthWord at hu
  unfold radiusLower widthWord at hd
  unfold rowsOf signedMids normWord centerWords at hr
  cases len <;> simp only [runBatch,hl,Bool.false_eq_true,Bool.not_false,Bool.not_true,
    Bool.true_eq_false,ite_false,ite_true,reduceCtorEq,Id.run,pure,eq_self] at ok
  cases mg <;> simp only [hm,Bool.false_eq_true,Bool.not_false,Bool.not_true,
    Bool.true_eq_false,ite_false,ite_true,reduceCtorEq,Id.run,pure,eq_self] at ok
  cases hg <;> simp only [hh,Bool.false_eq_true,Bool.not_false,Bool.not_true,
    Bool.true_eq_false,ite_false,ite_true,reduceCtorEq,Id.run,pure,eq_self] at ok
  cases ub <;> simp only [hu,Bool.false_eq_true,Bool.not_false,Bool.not_true,
    Bool.true_eq_false,ite_false,ite_true,reduceCtorEq,Id.run,pure,eq_self] at ok
  cases lb <;> simp only [hd,Bool.false_eq_true,Bool.not_false,Bool.not_true,
    Bool.true_eq_false,ite_false,ite_true,reduceCtorEq,Id.run,pure,eq_self] at ok
  cases rows with
  | none => rw [hr] at ok;contradiction
  | some s => exact ⟨rfl,rfl,rfl,rfl,rfl,s,rfl,by simpa only [hr,centerWords,normWord,widthWord] using ok⟩

private theorem guard_at {p : Ops} {bits cap : Nat} {xs : List Nat}
    (h : xs.all (coordGuard p bits cap) = true) (len : xs.length=8) (j : Fin 8) :
    fits p (xs.getD j.val 0) bits = true ∧ ge p (cap*p.one) (xs.getD j.val 0) = p.one := by
  have hj : j.val < xs.length := by rw [len];exact j.isLt
  have mem : xs.getD j.val 0 ∈ xs := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];exact List.getElem_mem _
  have H := List.all_eq_true.mp h _ mem
  simpa only [coordGuard,Bool.and_eq_true,beq_iff_eq] using H

/-- A row proof returns exact aggregates. The signed and unsigned columns must
be the very ones fed to readRows by the executable. The theorem discharges
geometry, radius, penalty, and all final arithmetic for arbitrary successful batches. -/
theorem runBatch_finish (getWeight : Ops → Nat → Nat → Nat) (checkIndex : Bool) (b : Batch)
    (w e : Fin b.lanes → Nat) (d : Fin b.lanes → Fin 8 → Int)

    (rows : ∀ s, b.mids.length=8 → (∀ (i : Fin b.lanes) (j : Fin 8), |atMid b.mids i.val j| ≤ 16384) →
      (∀ j : Fin 8, pack (fun i : Fin b.lanes => slot (b.mids.getD j.val 0) i.val) = b.mids.getD j.val 0) →
      normWord b = pack (fun i : Fin b.lanes => looseNorm (atMid b.mids i.val)) →
      rowsOf getWeight checkIndex b = some s → s = totalOf w e d ∧
      (∀ i, w i < 2^29) ∧ (∀ i, e i < 2^61) ∧ ∀ i j, |d i j| ≤ 2^30*(w i:Int))
    (ok : runBatch getWeight checkIndex b = true) (i : Fin b.lanes) :
    PN4.StrictFinish.finish (atBox b.lanes b.mids b.widths i) (w i) ((e i:Int)-14*w i) (d i) true = true := by
  obtain ⟨shape,ms,hs,up,lo,s,rd,fin⟩ := runBatch_parts getWeight checkIndex b ok
  simp only [shapeGuard,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at shape
  obtain ⟨hm,mb,canon⟩ := decode_mids b.mids shape.1.2 (guard_at ms shape.1.2)
  obtain ⟨hw,hb⟩ := decode_widths b.widths shape.2 (guard_at hs shape.2)
  let m (i : Fin b.lanes) := atMid b.mids i.val
  let h (i : Fin b.lanes) (j : Fin 8) := slot (b.widths.getD j.val 0) i.val
  let N (i : Fin b.lanes) := looseNorm (m i)
  let HH (i : Fin b.lanes) := widthNorm (h i)
  let R (i : Fin b.lanes) := slot b.radius i.val
  have eqM : centerWords b = List.ofFn (fun j : Fin 8 => word96 (fun i => m i j)) := hm
  have eqH : b.widths = List.ofFn (fun j : Fin 8 => pack (fun i => h i j)) := hw
  have eqN : normWord b = pack N := by
    unfold normWord;rw [eqM];exact midpoint_norm_pack m mb
  have eqHH : widthWord b = pack HH := by
    unfold widthWord;rw [eqH];exact width_norm_pack h hb
  have hN (i) := (looseNorm_bounds (m i) (mb i)).2
  have hH (i) := widthNorm_bounds (h i) (hb i)
  obtain ⟨uf,ug⟩ := Bool.and_eq_true_iff.mp up
  have ug' := beq_iff_eq.mp ug
  change ge (ops b.lanes) (square (ops b.lanes) b.radius 17) (widthWord b) = _ at ug'
  have lg := beq_iff_eq.mp lo
  change ge (ops b.lanes) (square (ops b.lanes) (b.radius-ge (ops b.lanes) b.radius (ops b.lanes).one) 17)
    (widthWord b) = _ at lg
  rw [eqHH] at ug' lg
  obtain ⟨eqR,rb⟩ := radius_pack HH hH b.radius uf ug' lg
  obtain ⟨eqS,hW,hE,hD⟩ := rows s shape.1.2 mb canon eqN rd
  rw [eqM,eqH,eqN,eqHH,eqR,eqS] at fin
  have pos := finishPacked_positive m d h w e N HH R hW hE hN hH (fun k => (rb k).1)
    mb hb hD fin i
  exact atBox_finish_of_positive b.lanes b.mids b.widths i (w i) (e i) (d i) (R i)
    (mb i) (rb i).2.1 (rb i).2.2 pos

end PN4.CrossLeaf.Full