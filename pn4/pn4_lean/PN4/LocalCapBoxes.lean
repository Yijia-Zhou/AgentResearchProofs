import PN4.LocalGeometry

namespace PN4.Local.CapBoxes
open PN4.Equality PN4.Certificate PN4.Local.CapMatrix

def mulB (z w : CB) : CB :=
  ((z.1.mul w.1).add (z.2.mul w.2).neg,(z.1.mul w.2).add (z.2.mul w.1))
theorem mulB_sound {z w x y} (h : encl z x) (g : encl w y) : encl (mulB z w) (x*y) := by
  exact ⟨(h.1.mul g.1).add (h.2.mul g.2).neg,(h.1.mul g.2).add (h.2.mul g.1)⟩
def realB (r : Ball) : CB := (r,Ball.pure 0)
theorem realB_sound {r : Ball} {x : ℝ} (h : r.Holds x) : encl (realB r) (x : ℂ) := ⟨h, by simp [realB,Ball.pure,Ball.Holds]⟩
def s5 : Ball := ⟨223606797749979/100000000000000,1/100000000000000⟩
def inv2 : Ball := ⟨70710678118655/100000000000000,1/100000000000000⟩
private theorem s5_sound : s5.Holds (Real.sqrt 5) := by
  unfold Ball.Holds s5
  norm_num
  apply abs_le.mpr
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5),Real.sqrt_nonneg 5]
private theorem inv2_sound : inv2.Holds ((Real.sqrt 2)⁻¹) := by
  have h : (Real.sqrt 2)⁻¹ = Real.sqrt 2/2 := by
    have hz : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [h]
  unfold Ball.Holds inv2
  norm_num
  apply abs_le.mpr
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]

def phase (e : I5) := mulB (realB s5) (measured 1 e 1)
private theorem phase_sound (e : I5) : encl (phase e) (omega^e.val) := by
  have H := mulB_sound (realB_sound s5_sound) (measured_sound 1 e 1)
  have hz : (Real.sqrt 5:ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<5)
  have he : (Real.sqrt 5:ℂ)*col (basis 1) e 1 = omega^e.val := by
    change _*(omega^((0*1^2+e.val*1)%5)/(Real.sqrt 5:ℂ)) = _
    rw [Nat.zero_mul,Nat.zero_add,Nat.mul_one,Nat.mod_eq_of_lt e.isLt]
    field_simp
  simpa only [he,phase] using H

def candidateB (l : Label) (x : I5) : CB :=
  mulB (realB inv2) (subB (measured l.1 (pair l.2.1).1 x)
    (mulB (phase l.2.2) (measured l.1 (pair l.2.1).2 x)))
noncomputable def ray (l : Label) := candidate (basis l.1) (pair l.2.1).1 (pair l.2.1).2 l.2.2
theorem candidateB_sound l x : encl (candidateB l x) (ray l x) := by
  have H := mulB_sound (realB_sound inv2_sound) (subB_sound (measured_sound l.1 (pair l.2.1).1 x)
    (mulB_sound (phase_sound l.2.2) (measured_sound l.1 (pair l.2.1).2 x)))
  simpa [candidateB,ray,candidate,div_eq_mul_inv, mul_comm ((Real.sqrt 2:ℂ)⁻¹)] using H

def lo (b : Box) (i : Fin 8) : ℚ := (b.getD i.val (0,0)).1
def hi (b : Box) (i : Fin 8) : ℚ := (b.getD i.val (0,0)).2
def mid (b : Box) (i : Fin 8) := (lo b i+hi b i)/2
def halfWidth (b : Box) (i : Fin 8) := (hi b i-lo b i)/2
def near (b : Box) (i : Fin 8) := max 0 (max (lo b i) (-hi b i))
def massQ (x : Fin 8 → ℚ) : ℚ := 16384^2 + ∑ i,(x i)^2
def chartB (b : Box) : I5 → CB := ![realB (Ball.pure 16384),
  (Ball.pure (mid b 0),Ball.pure (mid b 1)),(Ball.pure (mid b 2), Ball.pure (mid b 3)),
  (Ball.pure (mid b 4),Ball.pure (mid b 5)),(Ball.pure (mid b 6),Ball.pure (mid b 7))]
private theorem chartB_sound b i : encl (chartB b i) (chart (fun j => (mid b j : ℝ)) i) := by
  fin_cases i <;> simp [chartB,chart,realB,encl,Ball.Holds,Ball.pure]

def projB (l : Label) (b : Box) : Ball :=
  let terms := fun i => mulB (starB (candidateB l i)) (chartB b i)
  let a : CB := (Ball.sum fun i => (terms i).1,Ball.sum fun i => (terms i).2)
  dotB a a

theorem projB_sound (l : Label) (b : Box) :
    (projB l b).Holds (Complex.normSq (amp (ray l) (chart (fun j => (mid b j:ℝ))))) := by
  let c := ray l
  let z := chart (fun j => (mid b j:ℝ))
  let terms := fun i => mulB (starB (candidateB l i)) (chartB b i)
  let a : CB := (Ball.sum fun i => (terms i).1,Ball.sum fun i => (terms i).2)
  have h i : encl (terms i) (star (c i)*z i) :=
    mulB_sound (starB_sound (candidateB_sound ..)) (chartB_sound ..)
  have H : encl a (amp c z) := by
    simp only [amp,Complex.re_sum,Complex.im_sum,encl,a]
    exact ⟨Ball.holds_sum (fun i => (h i).1), Ball.holds_sum (fun i => (h i).2)⟩
  have hh := dotB_sound H H
  change a.1.mul a.1 |>.add (a.2.mul a.2) |>.Holds _ at hh
  change (dotB a a).Holds (Complex.normSq (amp c z))
  simpa [Complex.normSq_apply,Complex.mul_re,dotB] using hh

/-- Radii measured in endpoint ticks. Rational witnesses may be rounded upward
outside Lean. All three squared inequalities are rechecked by the kernel. -/
def check (l : Label) (b : Box) (U H : ℚ) : Bool :=
  let P := projB l b
  decide (0 ≤ U ∧ 0 ≤ H ∧ massQ (mid b)-(P.c-P.r) ≤ U^2 ∧
    (∑ i,(halfWidth b i)^2) ≤ H^2 ∧ 90*(U+H)^2 ≤ massQ (near b))

private theorem real_mass (x : Fin 8 → ℝ) : PN4.mass (chart x) = 16384^2+∑ i,(x i)^2 := by
  change Certificate.mass x = _
  rw [mass_eq]
  simp [Fin.sum_univ_succ]
  ring

theorem distance_sound {l : Label} {b : Box} {U H low : ℚ}
    (hp : (low:ℝ) ≤ Complex.normSq (amp (ray l) (chart fun j => (mid b j:ℝ))))
    (hU : 0 ≤ U) (hH : 0 ≤ H) (hP : massQ (mid b) - low ≤ U^2)
    (hS : (∑ i,(halfWidth b i)^2) ≤ H^2) (hL : 90*(U+H)^2 ≤ massQ (near b))
    {x : Fin 8 → ℝ} (hx : contains b x) :
    0 ≤ 1-overlap (ray l) x ∧ 1-overlap (ray l) x ≤ 1/90 := by
  let m : Fin 8 → ℝ := fun j => mid b j
  have hunit : PN4.mass (ray l) = 1 := by
    have h : IsDensity (projector (ray l)) := state_density l
    exact_mod_cast (proj_trace (ray l)) ▸ h.2
  let nearReal := fun i : Fin 8 => (near b i : ℝ)
  apply cap_geometry (c := ray l) (m := chart m) (x := chart x) hunit
    (U := (U:ℝ)) (H := (H:ℝ)) (L := (massQ (near b):ℝ))
  · have h := (Rat.cast_le (K:=ℝ)).2 hP
    simp only [massQ,Rat.cast_add,Rat.cast_sub,Rat.cast_sum,Rat.cast_pow,Rat.cast_ofNat] at h
    rw [real_mass]
    dsimp only [m]
    linarith only [h,hp]
  · have hpoint (i : Fin 8) : (x i-m i)^2 ≤ (halfWidth b i : ℝ)^2 := by
      obtain ⟨ha,hb⟩ := hx i
      simp only [List.getD_eq_getElem?_getD] at ha hb
      have hN : 0 ≤ (halfWidth b i : ℝ) := by
        simp [halfWidth,hi,lo]; linarith
      apply sq_le_sq.mpr
      rw [abs_of_nonneg hN]
      apply abs_le.mpr
      simp [m,halfWidth,mid,hi,lo]
      constructor <;> linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
    have he : PN4.mass (chart x-chart m) = ∑ i, (x i-m i)^2 := by
      simp [PN4.mass,chart,Complex.normSq_apply,Fin.sum_univ_succ,_root_.sq]
      ring
    rw [he]
    exact hsum.trans (by exact_mod_cast hS)
  · have hs (i : Fin 8) : 0 ≤ nearReal i ∧ nearReal i ≤ |x i| := by
      simp only [nearReal,near,Rat.cast_max,Rat.cast_zero,Rat.cast_neg,max_le_iff,lo,hi,Rat.cast_intCast]
      exact ⟨le_max_left ..,⟨abs_nonneg _, (hx i).1.trans (le_abs_self _),
        (neg_le_neg (hx i).2).trans (neg_le_abs _)⟩⟩
    have hs' i : (nearReal i)^2 ≤ (x i)^2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (hs i).1]
      exact (hs i).2
    rw [real_mass]
    simp only [massQ,Rat.cast_add,Rat.cast_sum,Rat.cast_pow,Rat.cast_ofNat]
    exact add_le_add le_rfl (Finset.sum_le_sum (fun i _ => hs' i))
  · exact_mod_cast hU
  · exact_mod_cast hH
  · exact mass_pos x
  · exact_mod_cast hL

theorem check_sound {l : Label} {b : Box} {U H : ℚ} (hc : check l b U H = true)
    {x : Fin 8 → ℝ} (hx : contains b x) :
    0 ≤ 1-overlap (ray l) x ∧ 1-overlap (ray l) x ≤ 1/90 := by
  obtain ⟨hU,hH,hP,hS,hL⟩ := of_decide_eq_true hc
  apply distance_sound _ hU hH hP hS hL hx
  push_cast
  linarith only [(abs_le.mp (projB_sound l b)).1]
theorem weakest_pass : check (2,2,3) Samples.weakCapBox (108210/64) (72320/64) = true := by decide +kernel
theorem centre_pass : check (0,2,0) Samples.centerCapBox (66529/64) (74157/64) = true := by decide +kernel

/-- The original cap with the weakest normalised geometric margin. -/
theorem weakest_sound {x : Fin 8 → ℝ} (hx : contains Samples.weakCapBox x) :
    0 ≤ 1-overlap (ray (2,2,3)) x ∧ 1-overlap (ray (2,2,3)) x ≤ 1/90 :=
  check_sound weakest_pass hx

#print axioms check_sound
#print axioms weakest_sound
end PN4.Local.CapBoxes

