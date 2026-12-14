import PN4.CrossLeafPenalty

namespace PN4.CrossLeaf.Full
set_option maxHeartbeats 800000
attribute [local irreducible] pack word96

def tailWord (p : Ops) (e n pen hh rad : Nat) : Nat :=
  let v := sub p (sub p (sub p (shl p e 28) (shl p (238453079*n) 20)) (shl p pen 1))
    (shl p (13*hh) 45)
  sub p ((6*v) &&& p.mask) (shl p rad 59)

private theorem tail_exact {n} (e : Fin n → Int) (N P HH R : Fin n → Nat)
    (hN : ∀ i,N i<2^32) (hP : ∀ i,P i<modulus) (hH : ∀ i,HH i<2^32) (hR : ∀ i,R i<2^17) :
    tailWord (ops n) (word96 e) (pack N) (pack P) (pack HH) (pack R) =
      word96 (fun i => exactMargin (N i) (HH i) (R i) (e i) (P i)) := by
  have mulWord (c : Nat) (f : Fin n → Nat) (hf : ∀ i,c*f i<modulus) :
      c*pack f = word96 (fun i => (c:Int)*(f i:Int)) := by
    rw [←pack_scale,direct_word _ hf]
    congr 1
  have qN (i) : 238453079*N i<modulus := by have := hN i;norm_num [modulus] at *;omega
  have qH (i) : 13*HH i<modulus := by have := hH i;norm_num [modulus] at *;omega
  unfold tailWord
  rw [mulWord _ _ qN,mulWord _ _ qH,direct_word _ hP,direct_word R (fun i => (hR i).trans (by decide))]
  simp only [word96_shl _ 28 (by decide),word96_shl _ 20 (by decide),word96_shl _ 1 (by decide),
    word96_shl _ 45 (by decide),word96_shl _ 59 (by decide),word96_sub,word96_scale 6 (by decide)]
  congr 1;funext i;unfold exactMargin;ring

/-- The nonnegative representation of every biased exact directional accumulator. -/
def totalOf {n} (w e : Fin n → Nat) (d : Fin n → Fin 8 → Int) : Total :=
  ⟨pack w,pack e,List.ofFn fun j => pack (fun i => dBias (w i) (d i j))⟩

theorem finishPacked_positive {n} (m d : Fin n → Fin 8 → Int) (h : Fin n → Fin 8 → Nat)
    (w e N HH R : Fin n → Nat) (hW : ∀ i,w i<2^29) (hE : ∀ i,e i<2^61)
    (hN : ∀ i,N i<2^32) (hH : ∀ i,HH i<2^32) (hR : ∀ i,R i<2^17)
    (hm : ∀ i j, |m i j|≤16384) (hh : ∀ i j,h i j≤16384)
    (hd : ∀ i j, |d i j|≤2^30*(w i:Int))
    (ok : finishPacked (ops n) (List.ofFn fun j => word96 (fun i => m i j))
      (List.ofFn fun j => pack (fun i => h i j)) (pack N) (pack HH) (pack R) (totalOf w e d) = true) :
    ∀ i, 0 < exactMargin (N i) (HH i) (R i) ((e i:Int)-14*w i)
      (exactPenalty (m i) (fun j => (h i j:Int)) (d i) (w i)) := by
  let p := ops n
  let mw := List.ofFn fun j : Fin 8 => word96 (fun i => m i j)
  let hw := List.ofFn fun j : Fin 8 => pack (fun i => h i j)
  let E := sub p (pack e) (14*pack w)
  let err := (4*pack w+1048576*p.one) <<< 14
  let pen := packedPenalty p mw hw (pack w) err (totalOf w e d).dirs
  let fin := tailWord p E (pack N) pen (pack HH) (pack R)
  change (ge p fin p.one == p.one && sign p fin == 0) = true at ok
  let pp (i : Fin n) := ∑ j, penaltyNat (m i j) (h i j) (w i) (d i j)
  have P : pen = pack pp := by
    change packedPenalty (ops n) mw hw (pack w) ((4*pack w+1048576*(ops n).one) <<< 14) _ = _
    rw [packed_err w]
    exact packed_penalty m d h w hm hh hW hd
  have psmall (i) : pp i<modulus := by
    have hp := (penalty_limits (m i) (fun j => (h i j:Int)) (d i) (w i)
      (Int.natCast_nonneg _) (by exact_mod_cast (hW i).le) (hm i)
      (fun j => ⟨Int.natCast_nonneg _,by exact_mod_cast hh i j⟩) (hd i)).2
    have eq : (pp i:Int) = _ := penaltyNat_cast (m i) (d i) (h i) (w i)
    rw [←eq] at hp
    norm_num [modulus] at hp ⊢
    omega
  let Z (i : Fin n) := exactMargin (N i) (HH i) (R i) ((e i:Int)-14*w i) (pp i)
  have word : fin = word96 Z := by
    dsimp only [fin,E,p];rw [packed_energy w e hW hE,P]
    exact tail_exact _ N pp HH R hN psmall hH hR
  have signed (i) : |Z i| < 2^95 := by
    dsimp only [Z]
    rw [show (pp i:Int) = _ from penaltyNat_cast (m i) (d i) (h i) (w i)]
    exact margin_signed_range (m i) (fun j => (h i j:Int)) (d i)
      ⟨Int.natCast_nonneg _,by exact_mod_cast (hN i).le⟩
      ⟨Int.natCast_nonneg _,by exact_mod_cast (hH i).le⟩
      ⟨Int.natCast_nonneg _,by exact_mod_cast (hR i).le⟩
      ⟨Int.natCast_nonneg _,by exact_mod_cast (hW i).le⟩
      ⟨Int.natCast_nonneg _,by exact_mod_cast (hE i).le⟩ (hm i)
      (fun j => ⟨Int.natCast_nonneg _,by exact_mod_cast hh i j⟩) (hd i)
  rw [word] at ok
  obtain ⟨ge0,sgn⟩ := Bool.and_eq_true_iff.mp ok
  intro i
  have v := positive_of_finish_sign Z signed (beq_iff_eq.mp ge0) (beq_iff_eq.mp sgn) i
  dsimp only [Z] at v
  rw [show (pp i:Int) = _ from penaltyNat_cast (m i) (d i) (h i) (w i)] at v
  exact v

end PN4.CrossLeaf.Full
