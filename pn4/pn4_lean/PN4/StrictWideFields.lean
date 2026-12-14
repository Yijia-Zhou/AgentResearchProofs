import PN4.StrictWideRows

set_option exponentiation.threshold 2048
namespace PN4.StrictWide
open PN4.Certificate
open Finset

def sourceIndex (k : Fin 30) : StrictFast.Index :=
  (Fin.cases none some (Fin.ofNat 6 (k.val/5)), Fin.ofNat 5 k.val)

theorem index_spec : ∀ k : Fin 30, StrictFast.atIndex (sourceIndex k) = k.val := by decide +kernel
theorem all_indices : StrictFast.indices = List.ofFn sourceIndex := by decide +kernel

def energy (m : Fin 8 → Int) (k : Fin 30) : Int :=
  let (r,i) := scalarAmp m k
  (r*r+i*i)/T
def weight (lookup : Nat → Int) (m : Fin 8 → Int) (k : Fin 30) : Int :=
  lookup (min K (max 1 (up ((energy m k+14)*8*K) (StrictFast.tickNorm m)))).toNat
def slope (m : Fin 8 → Int) (k : Fin 30) (j : Fin 8) : Int :=
  let (r,i) := scalarAmp m k
  (dirNumer k r i j).tdiv A

def tagged (grad : Fin 8 → Nat) (w e : Nat) (j : Fin 10) : Nat :=
  if hj : j.val < 8 then grad ⟨j.val,hj⟩ else if j.val=8 then w else e

theorem word_tagged (g : Fin 8 → Nat) (w e : Nat) :
    word (tagged g w e) = word g + (w <<< 512) + (e <<< 576) := by
  simp [word,tagged,radix,Nat.shiftLeft_eq]
  ring

def rowFields (lookup : Nat → Int) (m : Fin 8 → Int) (k : Fin 30) : Fin 10 → Nat :=
  fun j => (weight lookup m k).toNat * tagged (fun v => (2^32+slope m k v).toNat) 1 (energy m k).toNat j

private theorem amp_bound (m : Fin 8 → Int) (hm : ∀ i, |m i| ≤ 16384) (k : Fin 30) :
    |(scalarAmp m k).1| ≤ 2^29 ∧ |(scalarAmp m k).2| ≤ 2^29 := by
  have H (i : Fin 60) : |(raw m i).tdiv 524288| ≤ 2^29 := by
    have ⟨l,u⟩ := abs_le.mp (raw_bound m hm i)
    simp only [Int.tdiv_eq_ediv,Int.dvd_iff_emod_eq_zero,show Int.sign (524288:Int)=1 by decide]
    apply abs_le.mpr
    norm_num at *
    split <;> omega
  rw [scalarAmp_parts];exact ⟨H _,H _⟩

theorem energy_bound (m : Fin 8 → Int) (hm : ∀ i, |m i|≤16384) (k : Fin 30) :
    0 ≤ energy m k ∧ energy m k ≤ 2^34 := by
  obtain ⟨hr,hi⟩ := amp_bound m hm k
  have hb {z : Int} (hz : |z| ≤ 2^29) : z*z ≤ 2^58 := by
    have hs : z^2 ≤ (2^29 : Int)^2 := sq_le_sq.mpr (by simpa using hz)
    nlinarith
  let r := (scalarAmp m k).1
  let i := (scalarAmp m k).2
  change 0 ≤ (r*r+i*i)/33554432 ∧ (r*r+i*i)/33554432 ≤ 2^34
  have h1 : r*r ≤ 2^58 := hb hr
  have h2 : i*i ≤ 2^58 := hb hi
  have h3 := mul_self_nonneg r; have h4 := mul_self_nonneg i
  norm_num only [Int.reducePow] at *; omega

theorem slope_bound (m : Fin 8 → Int) (hm : ∀ i, |m i|≤16384) (k : Fin 30) (j : Fin 8) :
    |slope m k j| ≤ 2^30 := by
  have ⟨hr,hi⟩ := amp_bound m hm k
  have ⟨hcr,hci⟩ := component_bound k j
  have hraw : |dirNumer k (scalarAmp m k).1 (scalarAmp m k).2 j| ≤ 2^60 := by
    apply (abs_add_le ..).trans
    simp only [abs_mul]
    exact (add_le_add (mul_le_mul hr hcr (abs_nonneg _) (by decide))
      (mul_le_mul hi hci (abs_nonneg _) (by decide))).trans (by decide)
  have hh := abs_le.mp hraw
  change |(dirNumer k (scalarAmp m k).1 (scalarAmp m k).2 j).tdiv A| ≤ _
  simp only [Int.tdiv_eq_ediv,Int.dvd_iff_emod_eq_zero,show Int.sign A=1 by decide]
  apply abs_le.mpr
  norm_num [A] at *
  split <;> omega

theorem fields_bound (lookup : Nat → Int) (hw : ∀ i, 0 ≤ lookup i ∧ lookup i < 2^24)
    (m : Fin 8 → Int) (hm : ∀ i, |m i| ≤ 16384) (k : Fin 30) (j : Fin 10) :
    rowFields lookup m k j ≤ 2^58 := by
  have hW : (weight lookup m k).toNat ≤ 2^24 := by have hh : 0 ≤ weight lookup m k ∧ weight lookup m k < 2^24 := hw _;omega
  have hp : tagged (fun v => (2^32+slope m k v).toNat) 1 (energy m k).toNat j ≤ 2^34 := by
    unfold tagged
    split
    · rename_i hj; change (2^32+slope m k ⟨j.val,hj⟩).toNat ≤ _; have h := abs_le.mp (slope_bound m hm k ⟨j.val,hj⟩);omega
    · split
      · decide
      · have h := energy_bound m hm k;omega
  exact (Nat.mul_le_mul hW hp).trans (by decide)

private theorem tail_amp (m : Fin 8 → Int) (hm : ∀ j, |m j|≤16384) (k : Fin 30) :
    let a := amplitudeWord m >>> (128*k.val)
    ((((a%radix : Nat):Int)-ampBias).tdiv 524288,
     (((((a>>>64)%radix : Nat):Int)-ampBias).tdiv 524288)) = scalarAmp m k := by
  dsimp only
  have hr := extracted_amp m hm (slot k 0)
  have hi := extracted_amp m hm (slot k 1)
  rw [scalarAmp_parts]
  unfold limb slot at hr hi
  simp only [Fin.val_zero,Fin.val_one,add_zero] at hr hi
  rw [←Nat.shiftRight_add]
  rw [show 128*k.val = 64*(2*k.val) by omega,
    show 64*(2*k.val)+64 = 64*(2*k.val+1) by omega]
  simp only [show radix=2^64 by decide,hr,hi,add_sub_cancel_left]
  simp [slot]

theorem rowTotal_eq (lookup : Nat → Int) (hw : ∀ i, 0 ≤ lookup i ∧ lookup i < 2^24)
    (m : Fin 8 → Int) (hm : ∀ j, |m j| ≤ 16384) (k : Fin 30) :
    rowTotal lookup (StrictFast.tickNorm m) k.val (amplitudeWord m >>> (128*k.val)) =
      some (word (rowFields lookup m k)) := by
  have et := tail_amp m hm k
  have er := congrArg Prod.fst et; have ei := congrArg Prod.snd et
  dsimp only at er ei
  unfold rowTotal; dsimp only;rw [er,ei]
  have wpos : 0 ≤ weight lookup m k ∧ weight lookup m k < 16777216 := hw _
  have hd := dirWord_eq k (scalarAmp m k).1 (scalarAmp m k).2
    (amp_bound m hm k).1 (amp_bound m hm k).2
  change (do
    guard (0 ≤ weight lookup m k && weight lookup m k < 16777216)
    return (weight lookup m k).toNat*
      (directionQuotients (dirBias*unit8+(scalarAmp m k).1*(dirRow[k]!).1+
        (scalarAmp m k).2*(dirRow[k]!).2 : Int).toNat + 2^512 + ((energy m k).toNat <<< 576))) = _
  simp only [decide_eq_true wpos.1,decide_eq_true wpos.2,Bool.true_and,guard_true,pure_bind]
  dsimp only at hd
  rw [hd]
  unfold rowFields
  rw [word_mul,word_tagged]
  rfl

end PN4.StrictWide




