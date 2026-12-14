import PN4.CrossLeafShapeCore
import PN4.CrossLeafDigits
import PN4.StrictFinish
import PN4.StrictRowBounds
import Mathlib.Tactic

namespace PN4.CrossLeaf.Full
open PN4.Certificate Finset

@[simp] theorem atBox_length (n : Nat) (mids widths : List Nat) (i : Fin n) :
    (atBox n mids widths i).length = 8 := by simp [atBox]

@[simp] theorem atBox_get (n : Nat) (mids widths : List Nat) (i : Fin n) (j : Fin 8) :
    (atBox n mids widths i).getD j.val (0,0) =
    (atMid mids i j-atWidth widths i j, atMid mids i j+atWidth widths i j) := by
  simp only [atBox,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos j.isLt,Option.getD_some]

@[simp] theorem atBox_mid (n : Nat) (mids widths : List Nat) (i : Fin n) (j : Fin 8) :
    StrictFast.mid (atBox n mids widths i) j = atMid mids i j := by
  simp only [StrictFast.mid,Certificate.mids,atBox,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_ofFn,dif_pos j.isLt,Option.map_some,Option.getD_some,Fin.eta] <;> omega

@[simp] theorem atBox_width (n : Nat) (mids widths : List Nat) (i : Fin n) (j : Fin 8) :
    StrictFast.width (atBox n mids widths i) j = atWidth widths i j := by
  simp only [StrictFast.width,Certificate.widths,atBox,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_ofFn,dif_pos j.isLt,Option.map_some,Option.getD_some,Fin.eta] <;> omega

theorem row_ordinal : ∀ k : Fin 30, StrictFast.atIndex (rowIndex k) = k.val := by decide +kernel
theorem indices_in_order : StrictFast.indices = List.ofFn rowIndex := by decide +kernel
theorem rows_in_order : Samples.rows = List.ofFn sourceRow := by decide +kernel
private theorem readRows_fold_aux (getWeight : Ops → Nat → Nat → Nat) (verifyIndex : Bool)
    (p : Ops) (m : List Int) (N : Nat) (rows : List Row) (acc : Total) :
    readRows getWeight verifyIndex p m N rows (List.replicate rows.length 0)
      (List.replicate rows.length 0) acc =
      rows.foldlM (fun a row => rowStep getWeight verifyIndex p m N a row 0 0) acc := by
  induction rows generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons,List.replicate_succ,readRows,List.foldlM_cons]
    cases he : rowStep getWeight verifyIndex p m N acc r 0 0 with
    | none => rfl
    | some a => exact ih a

theorem readRows_fold (getWeight : Ops → Nat → Nat → Nat) (verifyIndex : Bool)
    (p : Ops) (m : List Int) (N : Nat) (acc : Total) :
    readRows getWeight verifyIndex p m N Samples.rows (List.replicate 30 0)
      (List.replicate 30 0) acc =
      (List.ofFn id : List (Fin 30)).foldlM
        (fun a k => rowStep getWeight verifyIndex p m N a (sourceRow k) 0 0) acc := by
  have hl : Samples.rows.length = 30 := by decide +kernel
  conv_lhs => rw [←hl, readRows_fold_aux]
  have hr : Samples.rows = (List.ofFn id : List (Fin 30)).map sourceRow := by
    rw [rows_in_order,List.map_ofFn];rfl
  rw [hr,List.foldlM_map]

/-- Induction on the original ordinal, restricted to successful calls. The same
    index k is used for the coefficient row, the invariant before k, and k+1
    after the step. Failure propagates through the Option fold. -/
theorem readRows_induct (getWeight : Ops → Nat → Nat → Nat) (verifyIndex : Bool)
    (p : Ops) (m : List Int) (N : Nat) (P : Nat → Total → Prop)
    (step : ∀ (k : Fin 30) (a b : Total), P k.val a →
      rowStep getWeight verifyIndex p m N a (sourceRow k) 0 0 = some b → P (k.val+1) b)
    {initial final : Total} (h₀ : P 0 initial)
    (success : readRows getWeight verifyIndex p m N Samples.rows (List.replicate 30 0)
      (List.replicate 30 0) initial = some final) : P 30 final := by
  let applyRow := fun a (k : Fin 30) => rowStep getWeight verifyIndex p m N a (sourceRow k) 0 0
  have H (xs : List (Fin 30)) (start : Nat) (a b : Total)
      (order : ∀ j : Fin xs.length, (xs[j]).val = start+j.val)
      (ha : P start a) (h : xs.foldlM applyRow a = some b) : P (start+xs.length) b := by
    induction xs generalizing start a with
    | nil => have e : a=b := Option.some.inj h; subst b; simpa using ha
    | cons k tail ih =>
      have hk : k.val = start := by simpa using order ⟨0,by simp⟩
      have ht (j : Fin tail.length) : (tail[j]).val = start+1+j.val := by
        have e := order ⟨j.val+1,by simpa using Nat.succ_lt_succ j.isLt⟩
        change (tail[j]).val = start+(j.val+1) at e;omega
      rw [List.foldlM_cons] at h
      cases he : applyRow a k with
      | none => simp [he] at h
      | some next =>
        have hn : P (start+1) next := by rw [←hk]; exact step k a next (hk.symm ▸ ha) he
        have h' : tail.foldlM applyRow next = some b := by simpa [he] using h
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (start+1) next ht hn h'
  rw [readRows_fold] at success
  have hf : ∀ j : Fin (List.ofFn (id : Fin 30 → Fin 30)).length,
      ((List.ofFn (id : Fin 30 → Fin 30))[j]).val = 0+j.val := by decide +kernel
  exact H (List.ofFn id) 0 initial final hf h₀ success

def prefixSum {α : Type} [AddCommMonoid α] (f : Fin 30 → α) (n : Nat) : α :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin 30 => j.val < n), f j

@[simp] theorem prefixSum_zero {α : Type} [AddCommMonoid α] (f : Fin 30 → α) :
    prefixSum f 0 = 0 := by simp [prefixSum]

theorem prefixSum_step {α : Type} [AddCommMonoid α] (f : Fin 30 → α) (k : Fin 30) :
    prefixSum f (k.val+1) = prefixSum f k.val + f k := by
  have he : Finset.univ.filter (fun j : Fin 30 => j.val < k.val + 1) =
      insert k (Finset.univ.filter (fun j : Fin 30 => j.val < k.val)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  unfold prefixSum
  rw [he,Finset.sum_insert (by simp),add_comm]

@[simp] theorem prefixSum_all {α : Type} [AddCommMonoid α] (f : Fin 30 → α) :
    prefixSum f 30 = ∑ j, f j := by simp [prefixSum]

theorem sourceRow_length : ∀ k : Fin 30, (sourceRow k).length = 9 := by decide +kernel
theorem sourceRow_entries : ∀ k : Fin 30, sourceRow k =
    List.ofFn (fun j : Fin 9 => (sourceRow k).getD j.val (0,0)) := by decide +kernel

/-- The two signed dot products consumed by shiftTrunc are exactly the integer
    amplitude numerators in the previously certified scalar checker. -/
theorem scalarAmp_from_dot (m : Fin 8 → Int) (k : Fin 30) :
    scalarAmp m k =
      ((dot (J::List.ofFn m) (sourceRow k) Prod.fst).tdiv 524288,
       (dot (J::List.ofFn m) (sourceRow k) Prod.snd).tdiv 524288) := by
  unfold scalarAmp amplitude dot
  conv => lhs; rw [sourceRow_entries k]
  conv => rhs; rw [sourceRow_entries k]
  simp [List.ofFn_succ]

theorem dot_as_sum (m : Fin 9 → Int) (k : Fin 30) (f : Int × Int → Int) :
    dot (List.ofFn m) (sourceRow k) f =
      ∑ j : Fin 9, m j * f ((sourceRow k).getD j.val (0,0)) := by
  conv => lhs;rw [sourceRow_entries k]
  simp [dot,List.ofFn_succ,Fin.sum_univ_succ]

theorem source_tail_get : ∀ (k : Fin 30) (j : Fin 8),
    (sourceRow k).tail.getD j.val (0,0) = (sourceRow k).getD j.succ.val (0,0) := by decide +kernel

theorem source_coeff_bound : ∀ (k : Fin 30) (j : Fin 9),
    |((sourceRow k).getD j.val (0,0)).1| ≤ A ∧ |((sourceRow k).getD j.val (0,0)).2| ≤ A := by decide +kernel

private theorem basis_offset : ∀ k : Fin 30,
    5*(Fin.ofNat 6 (k.val/5)).val+(Fin.ofNat 5 k.val).val = k.val := by decide +kernel

theorem scalarAmp_bounds {m : Fin 8 → Int} (hm : ∀ j, |m j| ≤ J) (k : Fin 30) :
    |(scalarAmp m k).1| ≤ 301989888 ∧ |(scalarAmp m k).2| ≤ 301989888 := by
  have h := StrictFinish.amplitude_bounds hm (Fin.ofNat 6 (k.val/5)) (Fin.ofNat 5 k.val)
  dsimp only at h
  rw [basis_offset k] at h
  exact h

private theorem dot_bound_of {m : Fin 8 → Int} (hm : ∀ j, |m j| ≤ J) (k : Fin 30)
    (sel : Int × Int → Int) (hsel : ∀ j : Fin 9, |sel ((sourceRow k).getD j.val (0,0))| ≤ A) :
    |dot (J::List.ofFn m) (sourceRow k) sel| < 2^50 := by
  let inp : Fin 9 → Int := Fin.cases J m
  have hl : List.ofFn inp = J :: List.ofFn m := by simp [inp,List.ofFn_succ]
  have hi (j : Fin 9) : |inp j| ≤ J := by
    refine Fin.cases ?_ (fun j => hm j) j
    change |(16384:Int)| ≤ 16384
    decide
  rw [←hl,dot_as_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans_lt
  calc ∑ j : Fin 9, |inp j * sel ((sourceRow k).getD j.val (0,0))| ≤ ∑ _ : Fin 9, J*A := by
         apply Finset.sum_le_sum;intro j _;rw [abs_mul]
         exact mul_le_mul (hi j) (hsel j) (abs_nonneg _) (by decide)
       _ < _ := by norm_num [J,A]

theorem source_dot_bounds {m : Fin 8 → Int} (hm : ∀ j, |m j| ≤ J) (k : Fin 30) :
    |dot (J::List.ofFn m) (sourceRow k) Prod.fst| < 2^50 ∧
    |dot (J::List.ofFn m) (sourceRow k) Prod.snd| < 2^50 :=
  ⟨dot_bound_of hm k _ (fun j => (source_coeff_bound k j).1),
   dot_bound_of hm k _ (fun j => (source_coeff_bound k j).2)⟩

theorem direction_raw_bound {m : Fin 8 → Int} (hm : ∀ j, |m j| ≤ J) (k : Fin 30) (j : Fin 8) :
    let c := (sourceRow k).tail.getD j.val (0,0)
    let a := scalarAmp m k
    |c.1*a.1+c.2*a.2| < 2^62 := by
  dsimp only
  rw [source_tail_get]
  obtain ⟨hx,hy⟩ := source_coeff_bound k j.succ
  obtain ⟨ha,hb⟩ := scalarAmp_bounds hm k
  apply (abs_add_le ..).trans_lt
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hx ha (abs_nonneg _) (by decide))
    (mul_le_mul hy hb (abs_nonneg _) (by decide))).trans_lt (by decide)

theorem scalarDir_bound {m : Fin 8 → Int} (hm : ∀ j, |m j| ≤ J) (k : Fin 30) (j : Fin 8) :
    |scalarDir m k j| ≤ 603979776 := by
  have H := StrictFinish.direction_bound hm (Fin.ofNat 6 (k.val/5)) (Fin.ofNat 5 k.val) j.succ
  dsimp only [rowEntry] at H
  rw [basis_offset] at H
  exact H

theorem scalarDir_get (m : Fin 8 → Int) (k : Fin 30) (j : Fin 8) :
    let a := scalarAmp m k
    let c := (sourceRow k).tail.getD j.val (0,0)
    (c.1*a.1+c.2*a.2).tdiv A = scalarDir m k j := by
  unfold scalarDir
  have h : ∀ (k : Fin 30) (j : Fin 8),
      (sourceRow k).tail.getD j.val (0,0) = (sourceRow k).getD j.succ.val (0,0) := by decide +kernel
  rw [h]

def scalarReading (lookup : Nat → Int) (m : Fin 8 → Int) (N : Int) (k : Fin 30) : StrictFast.Reading :=
  let w := lookup (scalarIndex m N k).toNat
  ⟨w,w*(scalarEnergy m k-14),fun j => w*scalarDir m k j, 0≤w⟩

theorem readGrid_at (lookup : Nat → Int) (m : Fin 8 → Int) (N : Int) (k : Fin 30) :
    (StrictFast.readGrid lookup (List.ofFn m) N (rowIndex k)).2 = scalarReading lookup m N k := by
  simp only [StrictFast.readGrid,row_ordinal]; rfl

theorem gridRows_in_order (lookup : Nat → Int) (b : Box) :
    (StrictFast.gridRows lookup b).map Prod.snd =
      List.ofFn (scalarReading lookup (StrictFast.mid b) (StrictFast.tickNorm (StrictFast.mid b))) := by
  unfold StrictFast.gridRows
  rw [indices_in_order,List.map_ofFn,List.map_ofFn]
  congr 1;funext k;exact readGrid_at .. 

theorem gridRows_sum (lookup : Nat → Int) (b : Box) (f : StrictFast.Reading → Int) :
    StrictFast.isum ((StrictFast.gridRows lookup b).map Prod.snd) f =
      ∑ k : Fin 30, f (scalarReading lookup (StrictFast.mid b) (StrictFast.tickNorm (StrictFast.mid b)) k) := by
  rw [gridRows_in_order,StrictFast.isum,List.map_ofFn,List.sum_ofFn];rfl

theorem gridRows_ok (lookup : Nat → Int) (hw : ∀ k, 0 ≤ lookup k) (b : Box) :
    ((StrictFast.gridRows lookup b).map Prod.snd).all StrictFast.Reading.ok = true := by
  rw [gridRows_in_order]
  apply List.all_eq_true.mpr
  intro r hr; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
  exact decide_eq_true (hw _)

end PN4.CrossLeaf.Full









