import PN4.LocalCapBoxes
import PN4.AnalyticLeaf

namespace PN4.Certificate.Domain
open Local.CapMatrix Local.CapBoxes PN4.Equality
noncomputable section

def ri (j : Fin 4) : Fin 8 := ⟨2*j.val,by omega⟩
def ii (j : Fin 4) : Fin 8 := ⟨2*j.val+1,by omega⟩
def coordSq (x : Fin 8 → ℝ) (j : Fin 4) := (x (ri j))^2+(x (ii j))^2
def far (b : Box) (i : Fin 8) : ℚ := max |lo b i| |hi b i|
def lowerSq (b : Box) (j : Fin 4) := (near b (ri j))^2+(near b (ii j))^2
def upperSq (b : Box) (j : Fin 4) := (far b (ri j))^2+(far b (ii j))^2

private theorem near_le {b : Box} {x : Fin 8 → ℝ} (hx : contains b x) (i : Fin 8) :
    0 ≤ (near b i : ℝ) ∧ (near b i : ℝ) ≤ |x i| := by
  simp only [near,Rat.cast_max,Rat.cast_zero,Rat.cast_neg,max_le_iff,lo,hi,Rat.cast_intCast]
  exact ⟨le_max_left ..,⟨abs_nonneg _,(hx i).1.trans (le_abs_self _),
    (neg_le_neg (hx i).2).trans (neg_le_abs _)⟩⟩

private theorem far_ge {b : Box} {x : Fin 8 → ℝ} (hx : contains b x) (i : Fin 8) :
    |x i| ≤ (far b i : ℝ) := by
  simp only [far,lo,hi,Rat.cast_max,Rat.cast_abs,Rat.cast_intCast]
  rw [abs_le]
  constructor
  · exact le_trans (neg_le_neg (le_max_left ..)) ((neg_abs_le _).trans (hx i).1)
  · exact (hx i).2.trans ((le_abs_self _).trans (le_max_right ..))

theorem sq_bounds {b : Box} {x : Fin 8 → ℝ} (hx : contains b x) (j : Fin 4) :
    (lowerSq b j : ℝ) ≤ coordSq x j ∧ coordSq x j ≤ (upperSq b j : ℝ) := by
  have loB (i) : (near b i : ℝ)^2 ≤ (x i)^2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (near_le hx i).1]; exact (near_le hx i).2)
  have hiB (i) : (x i)^2 ≤ (far b i : ℝ)^2 :=
    sq_le_sq.mpr ((far_ge hx i).trans (le_abs_self _))
  simp only [lowerSq,upperSq,coordSq,Rat.cast_add,Rat.cast_pow]
  exact ⟨add_le_add (loB _) (loB _),add_le_add (hiB _) (hiB _)⟩

def boxCoordinate (b : Box) (i : Fin 8) : Ball := ⟨mid b i,halfWidth b i⟩
private theorem coord_sound {b : Box} {x : Fin 8 → ℝ} (hx : contains b x) (i : Fin 8) :
    (boxCoordinate b i).Holds (x i) := by
  have H := hx i
  unfold boxCoordinate Ball.Holds
  simp only [mid,halfWidth,lo,hi,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_intCast]
  exact abs_le.mpr ⟨by linarith [H.1], by linarith [H.2]⟩

def chartHull (b : Box) : I5 → CB := Fin.cases (realB (Ball.pure 16384)) fun j =>
  (boxCoordinate b (ri j),boxCoordinate b (ii j))

private theorem chartHull_sound {b : Box} {x : Fin 8 → ℝ} (hx : contains b x) (i : I5) :
    encl (chartHull b i) (chart x i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [chartHull,realB,chart,encl,Ball.Holds,Ball.pure]
  · fin_cases j <;> exact ⟨coord_sound hx _,coord_sound hx _⟩

def ampHull (b : Box) (a k : I5) : CB :=
  let terms := fun j => mulB (starB (measured a.succ k j)) (chartHull b j)
  (Ball.sum fun j => (terms j).1, Ball.sum fun j => (terms j).2)

theorem ampHull_sound {b : Box} {x : Fin 8 → ℝ} (hx : contains b x) (a k : I5) :
    encl (ampHull b a k) (amp (col (some a) k) (chart x)) := by
  have H j := mulB_sound (starB_sound (measured_sound a.succ k j)) (chartHull_sound hx j)
  simp only [amp,ampHull,Complex.re_sum,Complex.im_sum,encl]
  exact ⟨Ball.holds_sum (fun j => (H j).1),Ball.holds_sum (fun j => (H j).2)⟩

def magBound (v : Ball) := |v.c| + v.r
def colUpper (b : Box) (a k : I5) :=
  (magBound (ampHull b a k).1)^2 + (magBound (ampHull b a k).2)^2

theorem colUpper_sound {b : Box} {x : Fin 8 → ℝ} (hx : contains b x) (a k : I5) :
    Complex.normSq (amp (col (some a) k) (chart x)) ≤ (colUpper b a k : ℝ) := by
  have H := ampHull_sound hx a k
  have Hb (z : ℝ) (p : Ball) (h : p.Holds z) : z^2 ≤ (magBound p : ℝ)^2 := by
    unfold Ball.Holds at h
    have he : |z| ≤ |(p.c:ℝ)|+(p.r:ℝ) := by
      calc |z| = |(p.c:ℝ)+(z-p.c)| := by congr 1; ring
           _ ≤ _ := (abs_add_le ..).trans (add_le_add le_rfl h)
    apply sq_le_sq.mpr
    apply le_trans _ (le_abs_self _)
    simpa [magBound] using he
  simpa [colUpper,Complex.normSq_apply,_root_.sq] using add_le_add (Hb _ _ H.1) (Hb _ _ H.2)

/-- Every condition is a geometric property of an actual low-minimum chart representative. -/
structure Eligible (x : Fin 8 → ℝ) : Prop where
  disk (j : Fin 3) : coordSq x j.castSucc ≤ 16384^2
  sector (j : Fin 2) : 4*|x (ii j.castSucc.castSucc)| ≤ 3*x (ri j.castSucc.castSucc)
  smallest (b : Option I5) (k : I5) : coordSq x 3 ≤ Complex.normSq (amp (col b k) (chart x))
  small : 48*coordSq x 3 < 16384^2 + ∑ j : Fin 3, coordSq x j.castSucc

inductive Test where
  | disk (j : Fin 3)
  | sector (j : Fin 2)
  | computational (j : Fin 3)
  | large
  | column (a k : I5)

/-- Exact rational versions of the independent review's 34 reasons. -/
def check (b : Box) : Test → Bool
  | .disk j => 16384^2 < lowerSq b j.castSucc
  | .sector j => 3*hi b (ri j.castSucc.castSucc) < 4*near b (ii j.castSucc.castSucc)
  | .computational j => upperSq b j.castSucc < lowerSq b 3
  | .large => 16384^2+(∑ j : Fin 3, min (16384^2:ℚ) (upperSq b j.castSucc)) ≤ 48*lowerSq b 3
  | .column a k => colUpper b a k < lowerSq b 3

private theorem comp_read (x : Fin 8 → ℝ) (j : Fin 4) :
    Complex.normSq (amp (col none j.succ) (chart x)) = coordSq x j := by
  simp [amp,col,apply_ite,ite_mul]
  fin_cases j <;> simp [chart,coordSq,ri,ii,Complex.normSq_apply,_root_.sq]

theorem check_excludes {b : Box} {t : Test} (hc : check b t = true)
    {x : Fin 8 → ℝ} (hx : contains b x) : ¬ Eligible x := by
  intro H
  cases t with
  | disk j =>
    have hc' : (16384:ℝ)^2 < (lowerSq b j.castSucc : ℝ) := by exact_mod_cast (of_decide_eq_true hc)
    exact hc'.not_ge ((sq_bounds hx j.castSucc).1.trans (H.disk j))
  | sector j =>
    have hc' : 3*(hi b (ri j.castSucc.castSucc):ℝ) < 4*(near b (ii j.castSucc.castSucc):ℝ) := by
      exact_mod_cast (of_decide_eq_true hc)
    have hu : x (ri j.castSucc.castSucc) ≤ (hi b (ri j.castSucc.castSucc):ℝ) := (hx _).2
    linarith [H.sector j,(near_le hx (ii j.castSucc.castSucc)).2]
  | computational j =>
    have hc' : (upperSq b j.castSucc:ℝ) < (lowerSq b 3:ℝ) := by exact_mod_cast (of_decide_eq_true hc)
    have hd := H.smallest none j.castSucc.succ
    rw [comp_read] at hd
    linarith [(sq_bounds hx j.castSucc).2,(sq_bounds hx 3).1]
  | large =>
    have hq := of_decide_eq_true hc
    change (16384^2+(∑ j : Fin 3, min (16384^2:ℚ) (upperSq b j.castSucc)) ≤ 48*lowerSq b 3) at hq
    have hc' := (Rat.cast_le (K:=ℝ)).2 hq
    push_cast at hc'
    have hm := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin 3) _ =>
      le_min (H.disk j) (sq_bounds hx j.castSucc).2)
    linarith [H.small,(sq_bounds hx 3).1]
  | column a k =>
    have hc' : (colUpper b a k : ℝ) < (lowerSq b 3 : ℝ) := by exact_mod_cast (of_decide_eq_true hc)
    linarith [H.smallest (some a) k,colUpper_sound hx a k,(sq_bounds hx 3).1]

/-- Actual noncomputational competitor leaf at original byte offset 404, reason 30. -/
def competitor404 : Box := [(6144,8192),(0,1280),(6144,8192),(-7680,-5120),
  (-10240,-8192),(-14336,-12288),(-3552,-2368),(-3552,-2368)]

theorem competitor404_excluded {x : Fin 8 → ℝ} (hx : contains competitor404 x) : ¬ Eligible x :=
  check_excludes (t:=.column 4 0) (by decide +kernel) hx

#print axioms check_excludes
#print axioms competitor404_excluded
end
end PN4.Certificate.Domain
