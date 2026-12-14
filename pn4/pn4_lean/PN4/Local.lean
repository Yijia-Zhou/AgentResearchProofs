import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Directional entropy on an affine complex line, in real and imaginary coordinates.
The exceptional set in the Taylor estimate can contain endpoint and multiple zeros. -/
noncomputable section
namespace PN4.Local
open Set Filter
open scoped Topology

/-- Squared amplitude and its half derivative. -/
def energy (x y u v t : ℝ) : ℝ := (x + t*u)^2 + (y + t*v)^2
def radial (x y u v t : ℝ) : ℝ := (x+t*u)*u + (y+t*v)*v
def speed (u v : ℝ) : ℝ := u^2+v^2

def contribution (x y u v t : ℝ) : ℝ :=
  -(energy x y u v t * Real.log (energy x y u v t))
def slopeTerm (x y u v t : ℝ) : ℝ :=
  -(2 * radial x y u v t * (Real.log (energy x y u v t) + 1))

theorem energy_deriv (x y u v t : ℝ) :
    HasDerivAt (energy x y u v) (2*radial x y u v t) t := by
  unfold energy radial
  apply HasDerivAt.congr_deriv (((((hasDerivAt_id t).mul_const u).const_add x).pow 2).add
    ((((hasDerivAt_id t).mul_const v).const_add y).pow 2))
  simp
  ring

private theorem zero_form {x y u v t : ℝ} (h : energy x y u v t = 0) (z : ℝ) :
    energy x y u v z = (z-t)^2 * speed u v ∧
    radial x y u v z = (z-t) * speed u v := by
  unfold energy at h
  have h₁ : x+t*u=0 := by nlinarith [sq_nonneg (y+t*v), sq_nonneg (x+t*u)]
  have h₂ : y+t*v=0 := by nlinarith [sq_nonneg (x+t*u), sq_nonneg (y+t*v)]
  have hx : x = -(t*u) := by linarith
  have hy : y = -(t*v) := by linarith
  rw [hx,hy]
  constructor <;> simp only [energy, radial, speed] <;> ring

private theorem zero_slope_form {x y u v t : ℝ} (h : energy x y u v t = 0) (z : ℝ) :
    slopeTerm x y u v z = -(2 * speed u v *
    ((z-t)*(Real.log (speed u v)+1) + 2*((z-t)*Real.log (z-t)))) := by
  rw [slopeTerm, (zero_form h z).1, (zero_form h z).2]
  by_cases he : z-t = 0
  · simp [he]
  by_cases hd : speed u v = 0
  · simp [hd]
  rw [Real.log_mul (pow_ne_zero _ he) hd, Real.log_pow]
  push_cast
  ring

/-- Includes constant affine amplitudes and a zero anywhere on the line. -/
theorem contribution_deriv (x y u v t : ℝ) :
    HasDerivAt (contribution x y u v) (slopeTerm x y u v t) t := by
  by_cases h : energy x y u v t = 0
  · have hs : slopeTerm x y u v t = 0 := by simp [zero_slope_form h]
    rw [hs, hasDerivAt_iff_tendsto_slope_zero]
    let D := speed u v
    have hc : Continuous (fun k : ℝ => -(D*(k*Real.log D + 2*(k*Real.log k)))) :=
      (continuous_const.mul ((continuous_id.mul continuous_const).add
        (continuous_const.mul Real.continuous_mul_log))).neg
    have hlim := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    convert hlim using 1
    · funext k
      simp only [contribution, h, zero_mul, neg_zero, sub_zero, smul_eq_mul,
        (zero_form h (t+k)).1, add_sub_cancel_left]
      change k⁻¹ * -(k^2*D * Real.log (k^2*D)) = _
      by_cases hk : k=0
      · simp [hk]
      by_cases hd : D=0
      · simp [hd]
      rw [Real.log_mul (pow_ne_zero _ hk) hd, Real.log_pow]
      push_cast
      field_simp
      ring
    · simp
  · apply HasDerivAt.congr_deriv ((Real.hasDerivAt_mul_log h).comp t (energy_deriv x y u v t)).neg
    simp [slopeTerm, mul_comm]

theorem continuous_slopeTerm (x y u v : ℝ) : Continuous (slopeTerm x y u v) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h : energy x y u v t = 0
  · simp_rw [funext (zero_slope_form h)]
    exact (continuous_const.mul (((continuous_id.sub continuous_const).mul continuous_const).add
      (continuous_const.mul (Real.continuous_mul_log.comp (continuous_id.sub continuous_const))))).neg.continuousAt
  · unfold slopeTerm radial energy at *
    fun_prop (disch := assumption)

/-- Half of the entropy Hessian away from the zero amplitude. -/
theorem slopeTerm_deriv {x y u v t : ℝ} (h : energy x y u v t ≠ 0) :
    HasDerivAt (slopeTerm x y u v)
      (-(2*speed u v*(Real.log (energy x y u v t)+1)
        +4*(radial x y u v t)^2 / energy x y u v t)) t := by
  have hr : HasDerivAt (radial x y u v) (speed u v) t := by
    unfold radial speed
    apply HasDerivAt.congr_deriv (((((hasDerivAt_id t).mul_const u).const_add x).mul_const u).add
      ((((hasDerivAt_id t).mul_const v).const_add y).mul_const v))
    simp
    ring
  apply HasDerivAt.congr_deriv (((hr.const_mul 2).mul (((energy_deriv x y u v t).log h).add_const 1)).neg)
  ring

theorem radial_sq_le (x y u v t : ℝ) :
    (radial x y u v t)^2 ≤ energy x y u v t * speed u v := by
  unfold radial energy speed
  nlinarith [sq_nonneg ((x+t*u)*v - (y+t*v)*u)]

/-- Matrix from the independent certificate, evidence/local.json, as its real quadratic form. -/
def integerCapForm (a b c d e f g h : ℝ) : ℝ :=
  1790406244453*a^2 + 481546602745*b^2 +
  1205609294474*(c^2+d^2+e^2+f^2+g^2+h^2) + 2*1203590090866*(c*g+d*h)

theorem integerCapForm_lower (a b c d e f g h : ℝ) :
    2019203608*(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2) ≤ integerCapForm a b c d e f g h := by
  unfold integerCapForm
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg e, sq_nonneg f,
    sq_nonneg (c+g), sq_nonneg (d+h)]



/-- Monotonicity across an arbitrary finite set of interior exceptional points.
Only continuity is used at the exceptional points. -/
theorem endpoint_le_of_deriv_off (bad : Finset ℝ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ z ∈ Ioo a b, z ∉ bad → ∃ d, HasDerivAt f d z ∧ 0 ≤ d) :
    f a ≤ f b := by
  classical
  induction bad using Finset.induction_on generalizing a b with
  | empty =>
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) hc (by
      intro z hz
      rw [interior_Icc] at hz
      obtain ⟨d, h, _⟩ := hd z hz (Finset.notMem_empty _)
      exact h.differentiableAt.differentiableWithinAt) (by
      intro z hz
      rw [interior_Icc] at hz
      obtain ⟨d, h, hpos⟩ := hd z hz (Finset.notMem_empty _)
      simpa [h.deriv] using hpos)
    exact hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  | @insert c bad _ ih =>
    by_cases hin : a < c ∧ c < b
    · apply le_trans (b := f c)
      · apply ih hin.1.le (hc.mono (Icc_subset_Icc_right hin.2.le))
        intro z hz hbad
        exact hd z ⟨hz.1, hz.2.trans hin.2⟩ (by simp [hz.2.ne, hbad])
      · apply ih hin.2.le (hc.mono (Icc_subset_Icc_left hin.1.le))
        intro z hz hbad
        exact hd z ⟨hin.1.trans hz.1, hz.2⟩ (by simp [hz.1.ne', hbad])
    · apply ih hab hc
      intro z hz hbad
      have hne : z ≠ c := fun h => hin (h ▸ hz)
      exact hd z hz (by simp [hne, hbad])

/-- Integration of a lower Hessian bound with a finite exceptional set.
The integration domain is the full closed segment. -/
theorem taylor_on_segment {F G : ℝ → ℝ} (K : ℝ) (bad : Finset ℝ)
    (hF : ∀ t ∈ Icc 0 1, HasDerivAt F (G t) t)
    (hG : ContinuousOn G (Icc 0 1))
    (hH : ∀ t ∈ Ioo 0 1, t ∉ bad → ∃ d, HasDerivAt G d t ∧ -(2*K) ≤ d) :
    F 0 + G 0 - K ≤ F 1 := by
  have hmono (x : ℝ) (hx : x ∈ Icc 0 1) : G 0 ≤ G x + 2*K*x := by
    have hl := endpoint_le_of_deriv_off (f := fun t => G t + 2*K*t) bad hx.1
      ((hG.mono (Icc_subset_Icc_right hx.2)).add (by fun_prop)) (by
        intro t ht hb
        obtain ⟨d, hD, hlow⟩ := hH t ⟨ht.1, ht.2.trans_le hx.2⟩ hb
        exact ⟨_, hD.add ((hasDerivAt_id t).const_mul (2*K)), by linarith⟩)
    simpa using hl
  let H := fun t => F t - G 0 * t + K*t^2
  have hD (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt H (G t-G 0 + 2*K*t) t := by
    apply HasDerivAt.congr_deriv (((hF t ht).sub ((hasDerivAt_id t).const_mul (G 0))).add
      (((hasDerivAt_id t).pow 2).const_mul K))
    simp
    ring
  have hm := endpoint_le_of_deriv_off (f := H) ∅ (a := 0) (b := 1) zero_le_one
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt) (by
      intro t ht _
      have hm := hmono t (Ioo_subset_Icc_self ht)
      exact ⟨_, hD t (Ioo_subset_Icc_self ht), by linarith⟩)
  dsimp [H] at hm
  linarith

/-- A log tangent bound at N/3, summed with the unnormalised directional weights. -/
theorem log_moment_bound {ι : Type*} [Fintype ι] (s w : ι → ℝ) {N U : ℝ}
    (hN : 0 < N) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, w i ≠ 0 → 0 < s i)
    (hsum : ∑ i, w i = 6*U) (hmom : ∑ i, w i * s i ≤ 2*N*U) :
    ∑ i, w i * Real.log (s i) ≤ (6*U) * Real.log (N/3) := by
  have ht : ∀ i, w i * Real.log (s i) ≤
      w i * Real.log (N/3) + (3/N)*(w i*s i) - w i := by
    intro i
    by_cases hz : w i = 0
    · simp [hz]
    have hsi := hs i hz
    have hd : 0 < N/3 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos hsi hd)
    rw [Real.log_div hsi.ne' hd.ne'] at hl
    have hc := mul_le_mul_of_nonneg_left hl (hw i)
    calc
      w i * Real.log (s i) ≤ w i * Real.log (N/3) + w i * (s i / (N/3) - 1) := by linarith
      _ = _ := by field_simp; ring
  calc
    _ ≤ _ := Finset.sum_le_sum fun i _ => ht i
    _ = (6*U)*Real.log (N/3) + (3/N)*(∑ i, w i*s i) - 6*U := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum]
    _ ≤ _ := by
      have hb := mul_le_mul_of_nonneg_left hmom (show 0 ≤ 3/N by positivity)
      have he : (3/N)*(2*N*U) = 6*U := by field_simp; ring
      linarith



private theorem regular_term {x y u v t : ℝ} (regular : speed u v = 0 ∨ energy x y u v t ≠ 0) :
    ∃ d, HasDerivAt (slopeTerm x y u v) d t ∧
      -(2*(3+Real.log (energy x y u v t))*speed u v) ≤ d := by
  rcases regular with h | h
  · have hu : u = 0 := by unfold speed at h; nlinarith [sq_nonneg v, sq_nonneg u]
    have hv : v = 0 := by unfold speed at h; nlinarith [sq_nonneg v, sq_nonneg u]
    subst u
    subst v
    rw [show slopeTerm x y 0 0 = (fun _ => 0) by funext z; simp [slopeTerm, radial]]
    simpa [speed] using
      (show ∃ d : ℝ, HasDerivAt (fun _ : ℝ => 0) d t ∧ 0 ≤ d from
        ⟨0, hasDerivAt_const t 0, le_rfl⟩)
  · refine ⟨_, slopeTerm_deriv h, ?_⟩
    have he : 0 < energy x y u v t :=
      lt_of_le_of_ne (by unfold energy; positivity) h.symm
    have hdiv := (div_le_iff₀ he).mpr (show 4*(radial x y u v t)^2 ≤
        (4*speed u v)*energy x y u v t by nlinarith [radial_sq_le x y u v t])
    linarith

private theorem exists_exception (x y u v : ℝ) :
    ∃ r : ℝ, ∀ t ≠ r, speed u v = 0 ∨ energy x y u v t ≠ 0 := by
  by_cases h : ∃ z, energy x y u v z = 0
  · obtain ⟨z,hz⟩ := h
    refine ⟨z, fun t ht => ?_⟩
    rw [(zero_form hz t).1]
    by_cases hd : speed u v = 0
    · exact Or.inl hd
    exact Or.inr (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ht)) hd)
  exact ⟨0, fun t _ => Or.inr (fun e => h ⟨t,e⟩)⟩

def normPath (n m U t : ℝ) := n+2*m*t+U*t^2

private theorem normPath_deriv (n m U t : ℝ) :
    HasDerivAt (normPath n m U) (2*(m+U*t)) t := by
  apply HasDerivAt.congr_deriv (((((hasDerivAt_id t).const_mul (2*m)).const_add n)).add
    (((hasDerivAt_id t).pow 2).const_mul U))
  simp
  ring

def homogeneousLine {ι : Type*} [Fintype ι] (x y u v : ι → ℝ) (n m U threshold t : ℝ) : ℝ :=
  6*(normPath n m U t * Real.log (normPath n m U t)) - threshold * normPath n m U t +
    ∑ i, contribution (x i) (y i) (u i) (v i) t

def homogeneousSlope {ι : Type*} [Fintype ι] (x y u v : ι → ℝ) (n m U threshold t : ℝ) : ℝ :=
  2*(m+U*t)*(6*(Real.log (normPath n m U t)+1)-threshold) +
    ∑ i, slopeTerm (x i) (y i) (u i) (v i) t

/-- Directional semiconvexity of the homogeneous entropy from Parseval and the
projective second moment. No positivity of individual amplitudes is required. -/
theorem homogeneous_taylor {ι : Type*} [Fintype ι] (x y u v : ι → ℝ) (n m U threshold : ℝ)
    (positiveNorm : ∀ t ∈ Icc (0:ℝ) 1, 0 < normPath n m U t)
    (parseval : ∑ i, speed (u i) (v i) = 6*U)
    (moment : ∀ t ∈ Ioo (0:ℝ) 1, ∑ i, speed (u i) (v i) * energy (x i) (y i) (u i) (v i) t
        ≤ 2*normPath n m U t*U) :
    homogeneousLine x y u v n m U threshold 0 + homogeneousSlope x y u v n m U threshold 0 -
      (12+threshold-6*Real.log 3)*U ≤ homogeneousLine x y u v n m U threshold 1 := by
  classical
  choose r hr using fun i => exists_exception (x i) (y i) (u i) (v i)
  apply taylor_on_segment _ (Finset.univ.image r)
  · intro t ht
    have hN := normPath_deriv n m U t
    have HD := (Real.hasDerivAt_mul_log (positiveNorm t ht).ne').comp t hN
    apply HasDerivAt.congr_deriv (((HD.const_mul 6).sub (hN.const_mul threshold)).add
      (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => contribution_deriv (x i) (y i) (u i) (v i) t)))
    unfold homogeneousSlope
    ring
  · apply ContinuousOn.add
    · intro t ht
      apply ContinuousAt.continuousWithinAt
      change ContinuousAt (fun z => 2*(m+U*z)*(6*(Real.log (normPath n m U z)+1)-threshold)) t
      have hLog := ((normPath_deriv n m U t).log (positiveNorm t ht).ne').continuousAt
      fun_prop
    · exact (continuous_finsetSum _ (fun i _ => continuous_slopeTerm (x i) (y i) (u i) (v i))).continuousOn
  · intro t ht hb
    let N := normPath n m U t
    let w := fun i => speed (u i) (v i)
    let s := fun i => energy (x i) (y i) (u i) (v i) t
    have hN : 0 < N := positiveNorm t (Ioo_subset_Icc_self ht)
    have hreg (i : ι) : w i = 0 ∨ s i ≠ 0 :=
      hr i t (fun eq => hb (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩))
    choose d hd hl using fun i => regular_term (hreg i)
    have logBound := log_moment_bound s w hN (fun i => by dsimp [w, speed]; positivity)
      (fun i hi => lt_of_le_of_ne (by dsimp [s,energy]; positivity) ((hreg i).resolve_left hi).symm)
      parseval (moment t ht)
    have hsum : -(6*(6*U) + 2*∑ i, w i*Real.log (s i)) ≤ ∑ i, d i := by
      calc
        _ = ∑ i, -(2*(3+Real.log (s i))*w i) := by
          simp_rw [show ∀ i, -(2*(3+Real.log (s i))*w i) =
            -(6*w i+2*(w i*Real.log (s i))) by intro i; ring]
          rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, parseval]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => hl i)
    have hNorm := normPath_deriv n m U t
    have hPre := ((((hasDerivAt_id t).const_mul U).const_add m).const_mul 2).mul
      (((((hNorm.log hN.ne').add_const 1).const_mul 6)).sub_const threshold)
    refine ⟨_, hPre.add (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)), ?_⟩
    change -(2*((12+threshold-6*Real.log 3)*U)) ≤
      2*(U*1)*(6*(Real.log N+1)-threshold) +
        (2*(m+U*t))*(6*(2*(m+U*t)/N)) + ∑ i, d i
    rw [Real.log_div hN.ne' (by norm_num)] at logBound
    have hpos : 0 ≤ (2*(m+U*t))*(6*(2*(m+U*t)/N)) := by
      have he : (2*(m+U*t))*(6*(2*(m+U*t)/N)) = 24*(m+U*t)^2/N := by ring
      rw [he]
      positivity
    linarith

end PN4.Local

