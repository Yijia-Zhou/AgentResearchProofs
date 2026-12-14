import PN4.LocalWeights
import PN4.EqualityCoefficients

namespace PN4.Local.CapMatrix
open PN4.Equality PN4.Certificate

/-- Rational centre and absolute error. -/
structure Ball where
  c : ℚ
  r : ℚ
  deriving Repr

namespace Ball
def pure (x : ℚ) : Ball := ⟨x,0⟩
def add (a b : Ball) : Ball := ⟨a.c+b.c,a.r+b.r⟩
def neg (a : Ball) : Ball := ⟨-a.c,a.r⟩
def mul (a b : Ball) : Ball :=
  ⟨a.c*b.c, |a.c| *b.r + |b.c| *a.r + a.r*b.r⟩
def Holds (a : Ball) (x : ℝ) : Prop := |x-a.c| ≤ a.r

theorem holds_pure (a : ℚ) : (pure a).Holds a := by simp [pure,Holds]
theorem Holds.add {a b : Ball} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (a.add b).Holds (x+y) := by
  unfold Holds Ball.add at *
  push_cast
  rw [show x+y-((a.c:ℝ)+b.c) = (x-a.c)+(y-b.c) by ring]
  exact (abs_add_le ..).trans (add_le_add ha hb)

theorem Holds.neg {a : Ball} {x : ℝ} (ha : a.Holds x) : a.neg.Holds (-x) := by
  unfold Ball.neg Holds
  push_cast
  rwa [show -x-(-(a.c:ℝ)) = -(x-a.c) by ring,abs_neg]

theorem Holds.mul {a b : Ball} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) : (a.mul b).Holds (x*y) := by
  unfold Holds Ball.mul at *
  push_cast
  rw [show x*y - (a.c:ℝ)*b.c = (a.c:ℝ)*(y-b.c) + (b.c:ℝ)*(x-a.c) + (x-a.c)*(y-b.c) by ring]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) ?_)
  · simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

def sum {n : Nat} (f : Fin n → Ball) : Ball :=
  ⟨∑ i, (f i).c, ∑ i, (f i).r⟩
theorem holds_sum {n : Nat} {f : Fin n → Ball} {x : Fin n → ℝ} (h : ∀ i, (f i).Holds (x i)) :
    (sum f).Holds (∑ i,x i) := by
  unfold Holds sum at *
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun i _ => h i))

end Ball

abbrev CB := Ball × Ball
def encl (z : CB) (x : ℂ) := z.1.Holds x.re ∧ z.2.Holds x.im
def starB (z : CB) : CB := (z.1,z.2.neg)
def iB (z : CB) : CB := (z.2.neg,z.1)
def addB (z w : CB) : CB := (z.1.add w.1,z.2.add w.2)
def subB (z w : CB) : CB := (z.1.add w.1.neg,z.2.add w.2.neg)
def dotB (z w : CB) : Ball := (z.1.mul w.1).add (z.2.mul w.2)

theorem starB_sound {z x} (hz : encl z x) : encl (starB z) (star x) := ⟨hz.1,hz.2.neg⟩
theorem iB_sound {z x} (hz : encl z x) : encl (iB z) (Complex.I*x) := by
  simpa [encl,iB,Complex.mul_re,Complex.mul_im] using And.intro hz.2.neg hz.1
theorem addB_sound {z w x y} (hz : encl z x) (hw : encl w y) : encl (addB z w) (x+y) :=
  ⟨hz.1.add hw.1,hz.2.add hw.2⟩
theorem subB_sound {z w x y} (hz : encl z x) (hw : encl w y) : encl (subB z w) (x-y) := by
  simpa [sub_eq_add_neg, encl,subB] using And.intro (hz.1.add hw.1.neg) (hz.2.add hw.2.neg)
theorem dotB_sound {z w x y} (hz : encl z x) (hw : encl w y) : (dotB z w).Holds (star x*y).re := by
  simpa [Complex.mul_re,Complex.star_def,dotB] using ((hz.1.mul hw.1).add (hz.2.mul hw.2))

def measured (d : Fin 6) (j x : I5) : CB :=
  let (a,b) := columnTicks (basis d) j x
  (⟨(a:ℚ)/1073741824, 1/1073741824⟩,⟨(b:ℚ)/1073741824,1/1073741824⟩)

theorem measured_sound (d : Fin 6) (j x : I5) : encl (measured d j x) (col (basis d) j x) := by
  have h := col_rounded (basis d) j x
  unfold rounded at h
  have helper (x : ℝ) (a : Int) (h : |1073741824*x-a| ≤ 51/100) :
      (Ball.mk ((a:ℚ)/1073741824) (1/1073741824)).Holds x := by
    unfold Ball.Holds
    push_cast
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    apply abs_le.mpr
    constructor <;> linarith
  exact ⟨helper _ _ h.1,helper _ _ h.2⟩

def direction {α : Type*} (add : α → α → α) (rot : α → α) (z : I5 → α) (i : Fin 8) : α :=
  let w := if i.val < 2 then add (z 0) (z 1) else z ⟨i.val/2+1, by omega⟩
  if i.val%2=0 then w else rot w

noncomputable def f (d : Fin 6) (j : I5) (i : Fin 8) : ℂ :=
  direction (·+·) (Complex.I*·) (fun x => star (col (basis d) j x)) i

def fB (d : Fin 6) (j : I5) (i : Fin 8) : CB :=
  direction addB iB (fun x => starB (measured d j x)) i

theorem fB_sound d j i : encl (fB d j i) (f d j i) := by
  have h x := starB_sound (measured_sound d j x)
  unfold fB f direction
  by_cases he : i.val%2=0 <;> by_cases hl : i.val < 2 <;> simp only [he,hl,ite_true,ite_false]
  · exact addB_sound (h 0) (h 1)
  · exact h _
  · exact iB_sound (addB_sound (h 0) (h 1))
  · exact iB_sound (h _)

noncomputable def alpha (d : Fin 6) (j : I5) := star (col (basis d) j 0) - star (col (basis d) j 1)
def alphaB (d : Fin 6) (j : I5) : CB := subB (starB (measured d j 0)) (starB (measured d j 1))
theorem alpha_sound d j : encl (alphaB d j) (alpha d j) :=
  subB_sound (starB_sound (measured_sound ..)) (starB_sound (measured_sound ..))

def shift : ℚ := 11065/10000 + 3 + 2*(1/90)*(1+200/29)*(28635/10000) + 14/100
def metric (i j : Fin 8) : ℚ := if i=j then (if i.val < 2 then 2 else 1) else 0

noncomputable def entry (i k : Fin 8) : ℝ :=
  (∑ d : Fin 6, ∑ j : I5, ((slopeLow (tag origin d j) : ℝ) * (star (f d j i)*f d j k).re -
    (2*(1+29/200)*(excessHigh (tag origin d j) : ℝ)) *
      ((star (alpha d j)*f d j i).re*(star (alpha d j)*f d j k).re))) - (shift:ℝ)*(metric i k:ℝ)

def entryB (i k : Fin 8) : Ball :=
  (Ball.sum fun d : Fin 6 => Ball.sum fun j : I5 =>
    let g := Ball.pure (slopeLow (tag origin d j))
    let h := Ball.pure (2*(1+29/200)*excessHigh (tag origin d j))
    let a := alphaB d j
    let u := fB d j i
    let v := fB d j k
    (g.mul (dotB u v)).add (h.mul ((dotB a u).mul (dotB a v))).neg
  ).add (Ball.pure (-(shift*metric i k)))

theorem entry_sound i k : (entryB i k).Holds (entry i k) := by
  unfold entryB entry
  apply Ball.Holds.add
  · apply Ball.holds_sum
    intro d
    apply Ball.holds_sum
    intro j
    apply Ball.Holds.add
    · exact (Ball.holds_pure _).mul (dotB_sound (fB_sound ..) (fB_sound ..))
    · have hl := ((Ball.holds_pure (2*(1+29/200)*excessHigh (tag origin d j))).mul
        ((dotB_sound (alpha_sound d j) (fB_sound d j i)).mul (dotB_sound (alpha_sound d j) (fB_sound d j k)))).neg
      push_cast at hl
      exact hl
  · simpa using Ball.holds_pure (-(shift*metric i k))

def rowOK (i : Fin 8) : Bool := decide ((∑ k, if i=k then 0 else |(entryB i k).c|+(entryB i k).r) ≤
  (entryB i i).c-(entryB i i).r)




set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rows_checked : ∀ i, rowOK i = true := by decide +kernel

theorem diagonal_dominant (i : Fin 8) : (∑ k, if i=k then 0 else |entry i k|) ≤ entry i i := by
  have ok := rows_checked i
  unfold rowOK at ok
  have ok' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true ok)
  push_cast at ok'
  have hl : ((entryB i i).c:ℝ)-(entryB i i).r ≤ entry i i := by
    have H := (abs_le.mp (entry_sound i i)).1
    linarith
  apply le_trans _ (ok'.trans hl)
  apply Finset.sum_le_sum
  intro k _
  by_cases eq : i=k
  · simp [eq]
  · simp only [if_neg eq]
    have H := abs_add_le (entry i k-(entryB i k).c) ((entryB i k).c:ℝ)
    rw [sub_add_cancel] at H
    push_cast
    have he := entry_sound i k
    unfold Ball.Holds at he
    linarith only [H,he]

theorem entry_symmetric (i k : Fin 8) : entry i k = entry k i := by
  have hm : metric i k = metric k i := by
    by_cases h : i=k <;> simp [metric,h,Ne.symm]
  unfold entry
  rw [hm]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Nonnegative quadratic form after subtracting the local target and all scalar
penalties (including 0.14), with the reference-centre tangent frame. -/
theorem matrix_lower (w : Fin 8 → ℝ) : 0 ≤ ∑ i, ∑ k, entry i k * w i * w k := by
  let a := fun i k => if i=k then 0 else |entry i k|
  have hsym (i k) : a i k = a k i := by
    by_cases h : i=k
    · simp [h]
    · simp only [a,if_neg h,if_neg (Ne.symm h), entry_symmetric i k]
  have hrow (i) := mul_le_mul_of_nonneg_right (diagonal_dominant i) (sq_nonneg (w i))
  have hsum : (∑ i, ∑ k, a i k * w i^2) ≤ ∑ i, entry i i * w i^2 := by
    simpa only [Finset.sum_mul,a] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  have hswap : (∑ i, ∑ k, a i k * w k^2) = ∑ i, ∑ k, a i k * w i^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _
    rw [hsym k i]
  have hpoint (i k) : (if i=k then 2*entry i i*w i^2 else 0) - (a i k * w i^2 + a i k * w k^2) ≤
      2*(entry i k*w i*w k) := by
    by_cases he : i=k
    · subst k; simp [a]; ring_nf; rfl
    simp only [a, if_neg he,zero_sub]
    by_cases hs : 0 ≤ entry i k
    · rw [abs_of_nonneg hs]
      nlinarith only [mul_nonneg hs (sq_nonneg (w i+w k))]
    · rw [abs_of_neg (lt_of_not_ge hs)]
      nlinarith only [mul_nonneg (neg_nonneg.mpr (le_of_lt (lt_of_not_ge hs))) (sq_nonneg (w i-w k))]
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Finset.sum_le_sum
    (s := Finset.univ) (fun k _ => hpoint i k))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at H
  simp only [mul_assoc (2:ℝ), ← Finset.mul_sum] at H
  linarith only [hswap,hsum,H]

#print axioms diagonal_dominant
#print axioms matrix_lower

end PN4.Local.CapMatrix


