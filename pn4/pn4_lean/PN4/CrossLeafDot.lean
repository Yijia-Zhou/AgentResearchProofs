import PN4.CrossLeafShape
import PN4.CrossLeafOps

namespace PN4.CrossLeaf.Full
open PN4.Certificate

private theorem poly_zero (n : Nat) : poly (fun _ : Fin n => (0:Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [poly,zero_add,ih,mul_zero]

/-- This is an identity of signed integers, prior to adding a bias or applying
    shiftTrunc. It holds even for unequal column/row lengths (zipWith semantics). -/
theorem dot_poly {n : Nat} (columns : List (Fin n → Int)) (row : Row) (sel : Int × Int → Int) :
    dot (columns.map poly) row sel =
      poly (fun i => dot (columns.map (fun f => f i)) row sel) := by
  induction columns generalizing row with
  | nil => simp [dot,poly_zero]
  | cons h t ih =>
    cases row with
    | nil => simp [dot,poly_zero]
    | cons c cs =>
      change poly h*sel c + dot (t.map poly) cs sel =
        poly (fun i => h i*sel c + dot (t.map (fun v => v i)) cs sel)
      rw [poly_add,ih]
      congr 1
      simpa only [mul_comm] using (poly_scale (sel c) h).symm

def signedColumns (n : Nat) (mids : List Nat) : List (Fin n → Int) :=
  (fun _ => J) :: List.ofFn (fun j : Fin 8 => fun i : Fin n => atMid mids i.val j)

theorem signedColumns_at (n : Nat) (mids : List Nat) (i : Fin n) :
    (signedColumns n mids).map (fun c => c i) = J::List.ofFn (atMid mids i.val) := by
  simp only [signedColumns,List.map_cons,List.map_ofFn,Function.comp_def]

theorem poly_const (n : Nat) (a : Int) : poly (fun _ : Fin n => a) = a*(ops n).one := by
  have h := poly_scale (n:=n) a (fun _ => (1:Int))
  rw [ops_one,copies,cast_pack]
  simpa only [mul_one,Int.natCast_one] using h

/-- The midpoint words are canonical packed values after the input fit check.
    Under that hypothesis the exact signed list passed by runBatch is the
    positional polynomial of the unbiased midpoint in each lane. -/
theorem signedColumns_words (n : Nat) (mids : List Nat) (hlen : mids.length=8)
    (canonical : ∀ j : Fin 8, pack (fun i : Fin n => slot (mids.getD j.val 0) i.val) =
      mids.getD j.val 0) :
    (signedColumns n mids).map poly =
    (16384*((ops n).one:Int)) :: mids.map (fun x : Nat => (x:Int)-16384*((ops n).one:Int)) := by
  simp only [signedColumns,List.map_cons,List.map_ofFn]
  congr 1
  · exact poly_const n J
  · apply List.ext_getElem
    · simp [hlen]
    · intro j hL hR
      have hj : j<8 := by simpa using hL
      have hc := congrArg (fun v : Nat => (v:Int)) (canonical ⟨j,hj⟩)
      rw [cast_pack] at hc
      have hget : mids.getD j 0 = mids[j]'(hlen ▸ hj) := by
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (hlen ▸ hj)]
      rw [hget] at hc
      simp only [List.getElem_ofFn,List.getElem_map,Function.comp_apply,atMid]
      rw [poly_sub,poly_const,hget]
      exact congrArg (fun a : Int => a-16384*((ops n).one:Int)) hc

theorem packed_source_dot (n : Nat) (mids : List Nat) (hlen : mids.length=8)
    (canonical : ∀ j : Fin 8, pack (fun i : Fin n => slot (mids.getD j.val 0) i.val) =
      mids.getD j.val 0) (k : Fin 30) (sel : Int × Int → Int) :
    dot ((16384*((ops n).one:Int)) :: mids.map (fun x : Nat => (x:Int)-16384*((ops n).one:Int)))
      (sourceRow k) sel =
    poly (fun i : Fin n => dot (J :: List.ofFn (atMid mids i.val)) (sourceRow k) sel) := by
  rw [←signedColumns_words n mids hlen canonical,dot_poly]
  simp only [signedColumns_at]

end PN4.CrossLeaf.Full

