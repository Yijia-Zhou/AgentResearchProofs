import PN4.LocalCapBoxes
namespace PN4.Local.CapBoxes
open PN4.Equality PN4.Certificate PN4.Local.CapMatrix
abbrev IntRow := I5 → Int × Int
def scale : ℚ := 1000000000
def calibrated (l : Label) (r : IntRow) : Bool := decide (∀ i,
    |scale*(candidateB l i).1.c-(r i).1| + scale*(candidateB l i).1.r ≤ 10 ∧
    |scale*(candidateB l i).2.c-(r i).2| + scale*(candidateB l i).2.r ≤ 10)

private theorem scaled_encl {a : Ball} {x : ℝ} {k : Int} (h : a.Holds x)
    (hk : |scale*a.c-k| + scale*a.r ≤ 10) : |(scale:ℝ)*x-k| ≤ 10 := by
  have hh := (Rat.cast_le (K:=ℝ)).2 hk
  push_cast at hh
  have h0 : (0:ℝ)≤scale := by norm_num [scale]
  have hd := abs_add_le ((scale:ℝ)*(x-a.c)) ((scale:ℝ)*a.c-k)
  rw [abs_mul,abs_of_nonneg h0,show (scale:ℝ)*(x-a.c)+((scale:ℝ)*a.c-k) = (scale:ℝ)*x-k by ring] at hd
  unfold Ball.Holds at h
  linarith only [hd,mul_le_mul_of_nonneg_left h h0,hh]

def xr (b : Box) : I5 → ℚ := ![16384,mid b 0,mid b 2,mid b 4,mid b 6]
def xi (b : Box) : I5 → ℚ := ![0,mid b 1,mid b 3,mid b 5,mid b 7]

def dotR (r : IntRow) (b : Box) : ℚ := ∑ i, ((r i).1*xr b i+(r i).2*xi b i)
def dotI (r : IntRow) (b : Box) : ℚ := ∑ i, ((r i).1*xi b i-(r i).2*xr b i)
def dotError (b : Box) : ℚ := ∑ i, 10*(|xr b i| + |xi b i|)
def lowerProj (r : IntRow) (b : Box) : ℚ :=
  ((max 0 (|dotR r b|-dotError b))^2 + (max 0 (|dotI r b|-dotError b))^2)/scale^2

private theorem dot_bound {l r} (hc : calibrated l r = true) (b : Box) :
    let z := chart fun j => (mid b j:ℝ)
    |(scale:ℝ)*(amp (ray l) z).re-dotR r b| ≤ dotError b ∧
    |(scale:ℝ)*(amp (ray l) z).im-dotI r b| ≤ dotError b := by
  have hc' := of_decide_eq_true hc
  have coeff i := candidateB_sound l i
  have hr i := scaled_encl (coeff i).1 (hc' i).1
  have hi i := scaled_encl (coeff i).2 (hc' i).2
  have zre i : (chart (fun j => (mid b j:ℝ)) i).re = (xr b i:ℝ) := by
    fin_cases i <;> norm_num [chart,xr]
  have zim i : (chart (fun j => (mid b j:ℝ)) i).im = (xi b i:ℝ) := by
    fin_cases i <;> norm_num [chart,xi]
  dsimp only
  simp only [amp,dotR,dotI,dotError,Rat.cast_sum,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_intCast,Rat.cast_ofNat,Rat.cast_abs, Complex.im_sum,Complex.re_sum,
    Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Finset.mul_sum,←Finset.sum_sub_distrib,zre,zim]
  constructor <;> apply (Finset.abs_sum_le_sum_abs ..).trans <;> apply Finset.sum_le_sum <;> intro i _
  · let a := (scale:ℝ)*(ray l i).re-(r i).1
    let d := (scale:ℝ)*(ray l i).im-(r i).2
    have E : |a*(xr b i:ℝ)+d*(xi b i:ℝ)| ≤ 10*(|((xr b i):ℝ)|+|((xi b i):ℝ)|) := by
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (hr i) (abs_nonneg _)) (mul_le_mul_of_nonneg_right (hi i) (abs_nonneg _))
    convert E using 2 <;> dsimp [a,d] <;> ring
  · let a := (scale:ℝ)*(ray l i).re-(r i).1
    let d := (scale:ℝ)*(ray l i).im-(r i).2
    have E : |a*(xi b i:ℝ)-d*(xr b i:ℝ)| ≤ 10*(|((xr b i):ℝ)|+|((xi b i):ℝ)|) := by
      apply (abs_sub ..).trans
      rw [abs_mul,abs_mul,mul_add,add_comm (10*|((xr b i):ℝ)|)]
      exact add_le_add (mul_le_mul_of_nonneg_right (hr i) (abs_nonneg _)) (mul_le_mul_of_nonneg_right (hi i) (abs_nonneg _))
    convert E using 2 <;> dsimp [a,d] <;> ring

private theorem clip_sq {x y e : ℝ} (h : |x-y| ≤ e) : (max 0 (|y|-e))^2 ≤ x^2 := by
  have hd : |y| ≤ |y-x|+|x| := by simpa using abs_add_le (y-x) x
  rw [abs_sub_comm] at hd
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (le_max_left ..)]
  exact max_le (abs_nonneg _) (by linarith)

theorem lowerProj_sound {l r} (hc : calibrated l r = true) (b : Box) :
    (lowerProj r b : ℝ) ≤ Complex.normSq (amp (ray l) (chart fun j => (mid b j:ℝ))) := by
  obtain ⟨hp,hq⟩ := dot_bound hc b
  have he := add_le_add (clip_sq hp) (clip_sq hq)
  rw [mul_pow,mul_pow] at he
  unfold lowerProj
  push_cast
  rw [div_le_iff₀ (by norm_num [scale] : (0:ℝ) < (scale:ℝ)^2),Complex.normSq_apply]
  linarith only [he]

def intCheck (r : IntRow) (b : Box) (u h : Nat) : Bool :=
  let U : ℚ := u/64
  let H : ℚ := h/64
  decide (massQ (mid b)-lowerProj r b ≤ U^2 ∧ (∑ i,(halfWidth b i)^2) ≤ H^2 ∧ 90*(U+H)^2 ≤ massQ (near b))

theorem intCheck_sound {l r b u h} (hc : calibrated l r = true) (hd : intCheck r b u h = true)
    {x : Fin 8 → ℝ} (hx : contains b x) :
    0 ≤ 1-overlap (ray l) x ∧ 1-overlap (ray l) x ≤ 1/90 := by
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true hd
  exact distance_sound (lowerProj_sound hc b) (by positivity) (by positivity) h₁ h₂ h₃ hx

#print axioms intCheck_sound
end PN4.Local.CapBoxes

