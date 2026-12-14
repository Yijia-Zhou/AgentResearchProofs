import PN4.CertificateDomainPacked
import PN4.CertificateDomainInt

namespace PN4.Certificate.Domain
open PN4.Local.CapMatrix PN4.Local.CapBoxes PN4.Equality
noncomputable section

private abbrev DI := PN4.DomainInt.Ivl
private def cv (s : ℚ) (u : DI) : Ball := ⟨(u.c:ℚ)/s,(u.r:ℚ)/s⟩
private def cvPair (s : ℚ) (u : DI × DI) : CB := (cv s u.1,cv s u.2)

private theorem mag_eq (n : Int) : (DomainInt.mag n : ℚ) = |(n:ℚ)| := by
  simp [DomainInt.mag]

private theorem cv_add (s : ℚ) (x y : DI) :
    cv s (DomainInt.add x y) = (cv s x).add (cv s y) := by
  cases x; cases y; simp [cv,DomainInt.add,Ball.add,add_div]
private theorem cv_neg (s : ℚ) (x : DI) : cv s (DomainInt.neg x) = (cv s x).neg := by
  cases x; simp [cv,DomainInt.neg,Ball.neg,neg_div]
private theorem cv_mul {s t : ℚ} (hs : 0<s) (ht : 0<t) (x y : DI) :
    cv (s*t) (DomainInt.mul x y) = (cv s x).mul (cv t y) := by
  cases x; cases y
  simp [cv,DomainInt.mul,Ball.mul,mag_eq,abs_div,abs_of_pos hs,abs_of_pos ht,add_div,div_mul_div_comm]
  <;> ring

private theorem cv_cmul {s t : ℚ} (hs : 0<s) (ht : 0<t) (z w : DI × DI) :
    cvPair (s*t) (DomainInt.complexMul z w) = mulB (cvPair s z) (cvPair t w) := by
  simp [cvPair,DomainInt.complexMul,mulB,cv_add,cv_neg,cv_mul hs ht]
private theorem cv_sum (s : ℚ) (f : I5 → DI) :
    cv s (DomainInt.sum5 f) = Ball.sum (fun j => cv s (f j)) := by
  simp [DomainInt.sum5,cv_add,Ball.sum,Ball.add,Fin.sum_univ_succ]
private theorem getBox (p : DomainInt.V8) (i : Fin 8) : (List.ofFn p).getD i.val (0,0) = p i := by
  fin_cases i <;> rfl
private theorem coord_map (p : DomainInt.V8) (i : Fin 8) :
    cv 2 (DomainInt.coordinate p i) = boxCoordinate (List.ofFn p) i := by
  fin_cases i <;> simp [cv,DomainInt.coordinate,boxCoordinate,mid,halfWidth,lo,hi,getBox]
private theorem cv_coord (p : DomainInt.V8) (j : I5) :
    cvPair 2 (DomainInt.coordPair p j) = chartHull (List.ofFn p) j := by
  refine Fin.cases ?_ (fun j => ?_) j
  · norm_num [cvPair,cv,DomainInt.coordPair,chartHull,realB,Ball.pure]
  · exact Prod.ext (coord_map p _) (coord_map p _)
private theorem iticks : ∀ a k j, DomainInt.ticks a k j = columnTicks (some a) k j := by decide +kernel
private theorem cv_coeff (a k j : I5) :
    cvPair 1073741824 (DomainInt.coeff a k j) = starB (measured a.succ k j) := by
  simp [cvPair,cv,DomainInt.coeff,iticks,measured,starB,Ball.neg,basis,neg_div]

private theorem scaledTerms (p : DomainInt.V8) (a k : I5) (j : I5) :
    cvPair 2147483648 (DomainInt.complexMul (DomainInt.coeff a k j) (DomainInt.coordPair p j)) =
      mulB (starB (measured a.succ k j)) (chartHull (List.ofFn p) j) := by
  rw [show (2147483648:ℚ)=1073741824*2 by norm_num,cv_cmul (by norm_num) (by norm_num),cv_coeff,cv_coord]

private theorem cv_upper (u : DI) : (DomainInt.upper u:ℚ) = 2147483648*magBound (cv 2147483648 u) := by
  simp [DomainInt.upper,cv,magBound,mag_eq,abs_div]
  ring

private theorem column_map (p : DomainInt.V8) (a k : I5) :
    (DomainInt.column p a k : ℚ) = 2147483648^2 * colUpper (List.ofFn p) a k := by
  let f := fun j => DomainInt.complexMul (DomainInt.coeff a k j) (DomainInt.coordPair p j)
  let g := fun j => mulB (starB (measured a.succ k j)) (chartHull (List.ofFn p) j)
  have hr j : cv 2147483648 (f j).1 = (g j).1 := congrArg Prod.fst (scaledTerms p a k j)
  have hi j : cv 2147483648 (f j).2 = (g j).2 := congrArg Prod.snd (scaledTerms p a k j)
  change ((DomainInt.upper (DomainInt.sum5 fun j => (f j).1)^2 + DomainInt.upper (DomainInt.sum5 fun j => (f j).2)^2 : Int) : ℚ) =
    _ * ((magBound (Ball.sum fun j => (g j).1))^2 + (magBound (Ball.sum fun j => (g j).2))^2)
  push_cast
  simp only [cv_upper,cv_sum,hr,hi]
  ring

private theorem lower_map (p : DomainInt.V8) (j : Fin 4) :
    (DomainInt.pairSq (DomainInt.near p) j:ℚ) = lowerSq (List.ofFn p) j := by
  fin_cases j <;> simp [lowerSq,near,lo,hi,DomainInt.pairSq,DomainInt.near,getBox,ri,ii,DomainInt.ri,DomainInt.ii]
private theorem upper_map (p : DomainInt.V8) (j : Fin 4) :
    (DomainInt.pairSq (DomainInt.far p) j:ℚ) = upperSq (List.ofFn p) j := by
  fin_cases j <;> simp [upperSq,far,lo,hi,DomainInt.pairSq,DomainInt.far,getBox,ri,ii,DomainInt.ri,DomainInt.ii,mag_eq]

def toTest : DomainInt.Reason → Test
  | .disk j => .disk j
  | .sector j => .sector j
  | .computational j => .computational j
  | .large => .large
  | .column a k => .column a k

theorem int_sound {p : DomainInt.V8} {t : DomainInt.Reason} (h : DomainInt.check p t = true) :
    check (List.ofFn p) (toTest t) = true := by
  cases t with
  | disk j =>
    apply decide_eq_true
    change _ < lowerSq _ _
    rw [← lower_map]
    exact_mod_cast (of_decide_eq_true h)
  | computational j =>
    apply decide_eq_true
    change upperSq _ _ < lowerSq _ _
    rw [← lower_map,← upper_map]
    exact_mod_cast (of_decide_eq_true h)
  | sector j =>
    apply decide_eq_true
    change 3*hi _ _ < 4*near _ _
    simp only [hi,near,lo,getBox]
    have H := of_decide_eq_true h
    change 3*(p _).2 < 4*(max 0 (max (p _).1 (-(p _).2))) at H
    exact_mod_cast H
  | large =>
    apply decide_eq_true
    change 16384^2 + _ ≤ 48*lowerSq _ _
    rw [←lower_map]
    simp only [Fin.sum_univ_succ,Fin.castSucc_zero,←upper_map]
    have X := of_decide_eq_true h
    change 16384^2 + min _ (DomainInt.pairSq (DomainInt.far p) 0) + min _ (DomainInt.pairSq (DomainInt.far p) 1)
      + min _ (DomainInt.pairSq (DomainInt.far p) 2) ≤ 48*DomainInt.pairSq (DomainInt.near p) 3 at X
    have X' := (Int.cast_le (R:=ℚ)).2 X
    push_cast at X'
    norm_num only [show (16384:ℚ)^2=268435456 by norm_num]
    simpa [add_assoc] using X'
  | column a k =>
    apply decide_eq_true
    change colUpper _ a k < lowerSq _ _
    have H : (DomainInt.column p a k:ℚ) < 2147483648^2*(DomainInt.pairSq (DomainInt.near p) 3:ℚ) := by
      exact_mod_cast (of_decide_eq_true h)
    rw [column_map,lower_map] at H
    linarith

theorem fast_packed_excludes {p : Nat} (hc : DomainInt.verify p = true) {x : Fin 8 → ℝ}
    (hx : contains (List.ofFn (DomainInt.bounds p)) x) : ¬ Eligible x := by
  unfold DomainInt.verify at hc
  split at hc
  · contradiction
  · exact check_excludes (int_sound hc) hx

#print axioms fast_packed_excludes
end
end PN4.Certificate.Domain
