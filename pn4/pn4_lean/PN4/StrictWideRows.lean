import PN4.StrictWideDigits
import PN4.EqualityGridSound

set_option maxRecDepth 4096
namespace PN4.StrictWide
open PN4.Certificate
open Finset

def coefficient (j : Fin 9) (i : Fin 60) : Int :=
  let p := (Samples.rows.getD (i.val/2) []).getD j.val (0,0)
  if i.val%2 = 0 then p.1 else p.2

def component (k : Fin 30) (v : Fin 8) : Int × Int :=
  (Samples.rows.getD k.val []).getD v.succ.val (0,0)

theorem columns_match : ∀ j : Fin 9, ampColumn[j]! = poly (coefficient j) := by decide +kernel
theorem rows_match : ∀ k : Fin 30, dirRow[k]! =
    (poly (fun j => (component k j).1), poly (fun j => (component k j).2)) := by decide +kernel
theorem coefficient_bound : ∀ (j : Fin 9) (i : Fin 60), |coefficient j i| ≤ 1073741824 := by decide +kernel
theorem component_bound : ∀ (k : Fin 30) (j : Fin 8),
    |(component k j).1| ≤ 1073741824 ∧ |(component k j).2| ≤ 1073741824 := by decide +kernel

theorem poly_sum {n} {ι : Type} (s : Finset ι) (f : ι → Fin n → Int) :
    poly (fun j => ∑ i ∈ s, f i j) = ∑ i ∈ s, poly (f i) := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    simp only [poly, ih, Finset.mul_sum, Finset.sum_add_distrib]

theorem asWord {n} (f : Fin n → Int) (h : ∀ j, 0 ≤ f j) :
    (poly f).toNat = word (fun j => (f j).toNat) := by
  have e : ((word (fun j => (f j).toNat)):Int) = poly f := by
    rw [word_cast]
    simp only [Int.toNat_of_nonneg (h _)]
  exact (congrArg Int.toNat e).symm

private theorem sum8 (f : Fin 8 → Int) : StrictFast.isum StrictFast.indices8 f = ∑ j, f j := by
  simp [StrictFast.isum,StrictFast.indices8,Fin.sum_univ_succ]

def input (m : Fin 8 → Int) (j : Fin 9) : Int := Fin.cases J m j

def raw (m : Fin 8 → Int) (i : Fin 60) := ∑ j : Fin 9, input m j * coefficient j i

theorem raw_bound (m : Fin 8 → Int) (hm : ∀ j, |m j| ≤ 16384) (i : Fin 60) :
    |raw m i| ≤ 9*16384*1073741824 := by
  have hc (j : Fin 9) : |input m j| ≤ 16384 := by
    refine Fin.cases ?_ (fun a => ?_) j
    · change |(16384:Int)| ≤ 16384; decide
    · exact hm a
  unfold raw
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc ∑ j : Fin 9, |input m j * coefficient j i| ≤ ∑ _ : Fin 9, (16384: Int)*1073741824 := by
         apply Finset.sum_le_sum; intro j _
         rw [abs_mul]
         exact mul_le_mul (hc j) (coefficient_bound j i) (abs_nonneg _) (by decide)
       _ = _ := by norm_num

theorem amplitudeWord_eq (m : Fin 8 → Int) (hm : ∀ j, |m j| ≤ 16384) :
    amplitudeWord m = word (fun j => (ampBias + raw m j).toNat) := by
  have hz (j) : 0 ≤ ampBias + raw m j := by
    have he := (abs_le.mp (raw_bound m hm j)).1; norm_num [ampBias] at *; omega
  rw [←asWord _ hz]
  unfold amplitudeWord
  apply congrArg Int.toNat
  have rep : (unit60:Int) = poly (fun _ : Fin 60 => (1:Int)) := by decide +kernel
  have c (j:Fin 9) : ampColumn[j]! = poly (coefficient j) := columns_match j
  rw [sum8,rep]
  change _ = poly (fun j => ampBias + ∑ v : Fin 9, input m v * coefficient v j)
  rw [poly_add,poly_sum]
  have hc : poly (fun _ : Fin 60 => ampBias) = ampBias * poly (fun _ : Fin 60 => (1:Int)) := by
    simpa only [mul_one] using (poly_mul (n:=60) ampBias (fun _ => (1:Int)))
  rw [hc]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [input,Fin.cases_zero,Fin.cases_succ,poly_mul]
  have h0 : ampColumn[0]! = poly (coefficient 0) := columns_match 0
  have hs (j : Fin 8) : ampColumn[j.val+1]! = poly (coefficient j.succ) := columns_match j.succ
  simp_rw [hs,h0]
  ring

def slot (k : Fin 30) (q : Fin 2) : Fin 60 := ⟨2*k.val+q.val,by omega⟩

def scalarAmp (m : Fin 8 → Int) (k : Fin 30) :=
  amplitude (Samples.rows.getD k.val []) (List.ofFn m)

private theorem rows_complete : ∀ k : Fin 30, Samples.rows.getD k.val [] =
    List.ofFn (fun j : Fin 9 => (Samples.rows.getD k.val []).getD j.val (0,0)) := by decide +kernel

theorem scalarAmp_parts (m : Fin 8 → Int) (k : Fin 30) :
    scalarAmp m k = ((raw m (slot k 0)).tdiv 524288, (raw m (slot k 1)).tdiv 524288) := by
  have a : (slot k 0).val/2 = k.val := by dsimp [slot]; omega
  have b : (slot k 1).val/2 = k.val := by dsimp [slot]; omega
  have c : (slot k 0).val%2 = 0 := by dsimp [slot]; omega
  have d : (slot k 1).val%2 ≠ 0 := by dsimp [slot]; omega
  simp only [scalarAmp,amplitude,raw,coefficient,a,b,c,d,if_true,if_false]
  conv_lhs => rw [rows_complete k]
  simp [List.ofFn_succ,Fin.sum_univ_succ,input]

theorem extracted_amp (m : Fin 8 → Int) (hm : ∀ j, |m j| ≤ 16384) (i : Fin 60) :
    ((limb (amplitudeWord m) i.val : Nat):Int) = ampBias + raw m i := by
  have hr (i : Fin 60) : (ampBias+raw m i).toNat < radix := by
    have he := abs_le.mp (raw_bound m hm i);norm_num [ampBias,radix] at *;omega
  have hz : 0 ≤ ampBias + raw m i := by
    have he := (abs_le.mp (raw_bound m hm i)).1;norm_num [ampBias] at *;omega
  rw [amplitudeWord_eq m hm,limb_word _ hr,dif_pos i.isLt,Int.toNat_of_nonneg hz]

def dirNumer (k : Fin 30) (r i : Int) (j : Fin 8) :=
  r*(component k j).1+i*(component k j).2

theorem dirWord_eq (k : Fin 30) (r i : Int) (hr : |r| ≤ 2^29) (hi : |i| ≤ 2^29) :
    let (a,b) := dirRow[k]!
    directionQuotients (dirBias*unit8+r*a+i*b : Int).toNat =
      word (fun j => (2^32+(dirNumer k r i j).tdiv (2^30) : Int).toNat) := by
  have hb (j) : |dirNumer k r i j| ≤ 2^60 := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    have ⟨ha,hb⟩ := component_bound k j
    calc _ ≤ (2^29: Int)*1073741824 + 2^29*1073741824 :=
           add_le_add (mul_le_mul hr ha (abs_nonneg _) (by decide)) (mul_le_mul hi hb (abs_nonneg _) (by decide))
         _ = _ := by decide
  let f := fun j => dirBias + dirNumer k r i j
  have h₀ (j) : 0 ≤ f j := by have hh := (abs_le.mp (hb j)).1; dsimp [f,dirBias];omega
  have h₁ (j) : (f j).toNat < 2^63 := by have hh := (abs_le.mp (hb j)).2; dsimp [f,dirBias];omega
  have rep : (unit8:Int) = poly (fun _ : Fin 8 => (1:Int)) := by decide +kernel
  rw [rows_match]
  dsimp only
  have e : dirBias*unit8+r*poly (fun j => (component k j).1)+i*poly (fun j => (component k j).2) = poly f := by
    rw [rep];unfold f dirNumer
    rw [poly_add,poly_add,poly_mul,poly_mul]
    have c := poly_mul (n:=8) dirBias (fun _ => (1:Int))
    simp only [mul_one] at c;rw [c];ring
  rw [e,asWord _ h₀,directionQuotients_word _ h₁]
  congr 1; funext j
  rw [Int.toNat_of_nonneg (h₀ j)]
  dsimp [f,dirBias];ring_nf

end PN4.StrictWide


