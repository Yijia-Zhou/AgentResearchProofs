import PN4.CrossLeafRow
import PN4.CrossLeafTotalsCore

namespace PN4.CrossLeaf.Full
open PN4.Certificate
set_option maxHeartbeats 160000
set_option maxRecDepth 2048
attribute [local irreducible] pack ops sourceRow scalarAmp scalarEnergy atMid

/-- The only guard of rowStep after disabling the optional external index
comparison. The statement keeps input and output definitional abbreviations 
so subsequent arithmetic rewrites never unfold the 30-row coefficient table. -/
private theorem accepted_row {n} (fn : Ops → Nat → Nat) (m : List Int) (r : Row)
    (N : Nat) (s out : Total)
    (hs : rowStep (fun p ix _ => fn p ix) false (ops n) m N s r 0 0 = some out) :
    let p := ops n
    let a := ampWord p m r Prod.fst
    let b := ampWord p m r Prod.snd
    let e := energyWord p a b
    let w := fn p (indicesWithUnit p.one e N)
    let bs := planes p.one w 24 0
    (fits p e 32 = true ∧ fits p w 24 = true) ∧
      out = ⟨s.weight+w,s.energy+rawMul e bs,
        r.tail.zipWith (fun c old => old+rawMul (directionWord p a b c) bs) s.dirs⟩ := by
  dsimp only
  let p := ops n
  let a := ampWord p m r Prod.fst
  let b := ampWord p m r Prod.snd
  let e := energyWord p a b
  let w := fn p (indicesWithUnit p.one e N)
  let bs := planes p.one w 24 0
  let result : Total := ⟨s.weight+w,s.energy+rawMul e bs,
      r.tail.zipWith (fun c old => old+rawMul (directionWord p a b c) bs) s.dirs⟩
  change (do
    guard (fits p e 32 && (!false || indicesWithUnit p.one e N == 0) && fits p w 24)
    pure result) = some out at hs
  change (fits p e 32 = true ∧ fits p w 24 = true) ∧ out = result
  cases h1 : fits p e 32 <;> cases h2 : fits p w 24 <;>
    simp [h1,h2,guard] at hs ⊢
  exact hs.symm

theorem rowStep_sound {n} (fn : Ops → Nat → Nat) (w : Nat → Nat) (H : WeightHom fn w n)
    (mids : List Nat) (hlen : mids.length=8)
    (canonical : ∀ j : Fin 8, pack (fun i : Fin n => slot (mids.getD j.val 0) i.val) =
      mids.getD j.val 0) (hm : ∀ (i : Fin n) j, |atMid mids i j| ≤ J)
    (N : Fin n → Nat) (hN : ∀ i,0<N i ∧ N i<2^32) (k : Fin 30)
    (s out : Total) (hl : s.dirs.length=8)
    (hs : rowStep (fun p ix _ => fn p ix) false (ops n) (signedRowMids n mids) (pack N)
      s (sourceRow k) 0 0 = some out) :
    RowFields w (fun i => atMid mids i) N k s out := by
  let m (i : Fin n) := atMid mids i.val
  let a (i : Fin n) := (scalarAmp (m i) k).1
  let b (i : Fin n) := (scalarAmp (m i) k).2
  let e (i : Fin n) := energyNat (m i) k
  let ix (i : Fin n) := indexCell (m i) (N i) k
  let v (i : Fin n) := w (ix i)
  have hidx i : 1 ≤ ix i ∧ ix i ≤ 262144 := by
    dsimp only [ix,indexCell,indexNat]
    exact ⟨le_min (by decide) (le_max_left ..),min_le_left ..⟩
  have heB i := energyNat_bound (m i) (hm i) k
  have hwB i := H.2 (ix i) (hidx i).1 (hidx i).2
  obtain ⟨ha,hb⟩ := ampWords_exact n mids hlen canonical hm k
  have h := accepted_row fn (signedRowMids n mids) (sourceRow k) (pack N) s out hs
  dsimp only at h
  rw [ha,hb,energyWords_exact m hm k] at h
  change (fits (ops n) (pack e) 32 = true ∧ _) ∧ _ at h
  have he := (fits_pack e heB 32 (by decide)).mp h.1.1
  have hi : indicesWithUnit (ops n).one (pack e) (pack N) = pack ix := by
    rw [ops_one]
    exact indicesPacked_pack e N he (fun i => (hN i).1) (fun i => (hN i).2)
  change (fits (ops n) (pack e) 32 = true ∧
    fits (ops n) (fn (ops n) (indicesWithUnit (ops n).one (pack e) (pack N))) 24 = true) ∧
    out = ⟨s.weight+fn (ops n) (indicesWithUnit (ops n).one (pack e) (pack N)),
      s.energy+rawMul (pack e) (planes (ops n).one (fn (ops n) (indicesWithUnit (ops n).one (pack e) (pack N))) 24 0),
      (sourceRow k).tail.zipWith (fun c old => old+rawMul (directionWord (ops n) (biasPack (2^31) a) (biasPack (2^31) b) c)
        (planes (ops n).one (fn (ops n) (indicesWithUnit (ops n).one (pack e) (pack N))) 24 0)) s.dirs⟩ at h
  rw [hi,H.1 ix hidx] at h
  obtain ⟨⟨_,hv⟩,hout⟩ := h
  have hw := (fits_pack v hwB 24 (by decide)).mp hv
  have heword : rawMul (pack e) (planes (ops n).one (pack v) 24 0) = pack (fun i => e i*v i) :=
    rawMul_packed e v (fun i => (he i).trans (by decide)) 24 (by decide) hw
  have hdir (j : Fin 8) :
      rawMul (directionWord (ops n) (biasPack (2^31) a) (biasPack (2^31) b)
        ((sourceRow k).tail.getD j.val (0,0))) (planes (ops n).one (pack v) 24 0) =
      pack (fun i => (2^32+scalarDir (m i) k j).toNat*v i) := by
    rw [dirWords_exact m hm k j,biasPack]
    apply rawMul_packed _ v _ 24 (by decide) hw
    intro i
    have h' : scalarDir (m i) k j ≤ 603979776 := (abs_le.mp (scalarDir_bound (hm i) k j)).2
    norm_num [modulus];omega
  refine ⟨hw,he,?_,?_,?_⟩
  · exact congrArg Total.weight hout
  · have hE := congrArg Total.energy hout
    change out.energy=s.energy+rawMul (pack e) (planes (ops n).one (pack v) 24 0) at hE
    exact hE.trans (congrArg (s.energy+·) heword)
  · have hD := congrArg Total.dirs hout
    change out.dirs = (sourceRow k).tail.zipWith (fun c old => old+
      rawMul (directionWord (ops n) (biasPack (2^31) a) (biasPack (2^31) b) c)
        (planes (ops n).one (pack v) 24 0)) s.dirs at hD
    rw [hD]
    conv_lhs => rw [asEight (sourceRow k).tail (0,0) (by simp [sourceRow_length]),asEight s.dirs 0 hl,zipWithFn]
    conv_rhs => rw [asEight s.dirs 0 hl,zipWithFn]
    apply congrArg (fun cols : Fin 8 → Nat => List.ofFn cols);funext j
    rw [hdir]

#print axioms rowStep_sound
end PN4.CrossLeaf.Full
