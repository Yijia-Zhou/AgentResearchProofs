import PN4.EqualityGrid
import PN4.WeightedTaylor
import PN4.CertificateThreshold

namespace PN4.Certificate

def idBasis : Option I5 → Fin 6 | none => 0 | some b => b.succ
@[simp] theorem col_idBasis (b) : columnBasis (idBasis b) = b := by cases b <;> rfl

noncomputable def centerZ (m : Fin 8 → Int) : Vec :=
  fun j => chart (fun k => (m k : ℝ)) j / 16384

noncomputable def displacement (v : Fin 8 → ℝ) : Vec :=
  ![0,⟨v 0,v 1⟩,⟨v 2,v 3⟩,⟨v 4,v 5⟩,⟨v 6,v 7⟩]

def mticks (m : Fin 8 → Int) : Int := 268435456 + ∑ j, (m j)^2

theorem center_norm (m : Fin 8 → Int) : PN4.mass (centerZ m) = (mticks m : ℝ)/268435456 := by
  simp [PN4.mass, centerZ, mticks, map_div₀, Complex.normSq_apply, Fin.sum_univ_succ,chart]
  ring

theorem delta_norm (v : Fin 8 → ℝ) : PN4.mass (displacement v) = ∑ j, (v j)^2 := by
  simp [PN4.mass,displacement,Fin.sum_univ_succ,Complex.normSq_apply]
  ring

theorem center_cross (m : Fin 8 → Int) (v : Fin 8 → ℝ) :
    crossTerm (centerZ m) (displacement v) = ∑ j, ((m j : ℝ)/16384)*v j := by
  simp [crossTerm,centerZ,chart,displacement,Fin.sum_univ_succ]
  ring

theorem center_amp (m : Fin 8 → Int) (i : Outcome) :
    amplitudes (centerZ m) i = chartAmp m (idBasis i.1) i.2 := by
  unfold chartAmp amplitudes amp centerZ
  simp only [col_idBasis, ←Finset.sum_div,mul_div_assoc']

theorem delta_amp (v : Fin 8 → ℝ) (i : Outcome) :
    amplitudes (displacement v) i = ∑ j, (v j : ℂ) * trueCoeff (idBasis i.1) i.2 j.succ := by
  unfold amplitudes amp
  simp [displacement,trueCoeff,columnSlot,isImagSlot,Fin.sum_univ_succ,col_idBasis]
  have hg (a b : ℝ) : (⟨a,b⟩ : ℂ) = ↑a+ ↑b * Complex.I := by apply Complex.ext <;> simp
  simp only [hg]
  ring

theorem cross_expansion (m : Fin 8 → Int) (v : Fin 8 → ℝ) (i : Outcome) :
    (star (amplitudes (centerZ m) i) * amplitudes (displacement v) i).re =
      ∑ j, (star (amplitudes (centerZ m) i) * trueCoeff (idBasis i.1) i.2 j.succ).re * v j := by
  rw [delta_amp,Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show ∀ z c : ℂ, star z*((v j:ℂ)*c) = (star z*c)*(v j:ℂ) by intros; ring]
  simp

def approxAmp (m : Fin 8 → Int) (i : Outcome) :=
  amplitude (Samples.rows.getD (5*(idBasis i.1).val+i.2.val) []) (List.ofFn m)
def energyTick (m : Fin 8 → Int) (i : Outcome) :=
  let a := approxAmp m i
  (sq a.1 + sq a.2)/T
def dirTick (m : Fin 8 → Int) (i : Outcome) (j : Fin 8) :=
  let a := approxAmp m i
  let p := rowEntry (idBasis i.1) i.2 j.succ
  (p.1*a.1+p.2*a.2).tdiv A

theorem center_mass_bounds (m : Fin 8 → Int) (hm : ∀ j, |(m j:ℝ)| ≤ 16384) :
    0 < PN4.mass (centerZ m) ∧ PN4.mass (centerZ m) ≤ 9 := by
  have p : ∀ j, 0 ≤ (m j:ℝ)^2 := fun _ => sq_nonneg _
  have q (j) : (m j : ℝ)^2 ≤ 16384^2 := sq_le_sq.mpr (by norm_num;exact hm j)
  rw [center_norm]
  simp only [mticks, Int.cast_add, Int.cast_ofNat,Int.cast_sum,Int.cast_pow]
  constructor
  · positivity
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => q j)
    norm_num at h; linarith

theorem readout_bounds (m : Fin 8 → Int) (hm : ∀ j, |(m j:ℝ)| ≤ 16384) (i : Outcome) :
    0 ≤ Complex.normSq (amplitudes (centerZ m) i) / PN4.mass (centerZ m) ∧
    Complex.normSq (amplitudes (centerZ m) i) / PN4.mass (centerZ m) ≤ 1 := by
  have h := (center_mass_bounds m hm).1
  constructor
  · exact div_nonneg (Complex.normSq_nonneg _) h.le
  · apply (div_le_one h).mpr
    simpa [amplitudes,PN4.col_mass] using cauchy_mass (col i.1 i.2) (centerZ m)

def GoodWeight (m : Fin 8 → Int) (w : Outcome → Weight) (i : Outcome) : Prop :=
    (w i).index = grid (energyTick m i) (mticks m) ∧ 0 ≤ (w i).value ∧ logCalibrated (w i) = true

noncomputable def weightR (w : Outcome → Weight) (i : Outcome) : ℝ := ((w i).value : ℝ)/1048576

theorem physical_weights (m : Fin 8 → Int) (hm : ∀ j, |(m j:ℝ)| ≤ 16384)
    (w : Outcome → Weight) (hw : ∀ i, GoodWeight m w i) (i : Outcome) :
    (0 < Complex.normSq (amplitudes (centerZ m) i)/PN4.mass (centerZ m) →
      weightR w i ≤ weightAt (centerZ m) i) ∧
    ‖amplitudes (centerZ m) i‖ * |weightAt (centerZ m) i - weightR w i| ≤ 3/500 := by
  let N := PN4.mass (centerZ m)
  let z := amplitudes (centerZ m) i
  let r := Complex.normSq z/N
  have hp := center_mass_bounds m hm
  have hN : 0 < N := hp.1
  have hNr : N*r = Complex.normSq z := by dsimp [r];field_simp
  have hz : Real.sqrt (N*r) = ‖z‖ := by rw [hNr,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  have hn : (mticks m:ℝ) = 268435456*N := by dsimp [N];rw [center_norm];ring
  have he : |(energyTick m i:ℝ)-33554432*(N*r)| ≤ 14 := by
    rw [hNr];dsimp [z];rw [center_amp]
    exact (energy_error m hm (idBasis i.1) i.2).le
  have hr := readout_bounds m hm i
  have hL := logCalibrated_sound (hw i).2.2
  have hg := grid_bounds _ _ N r hN hn hr.1 hr.2 he
  constructor
  · intro h
    change weightR w i ≤ -Real.log r
    have hh : r ≤ ((w i).index:ℝ)/K := by rw [(hw i).1];exact hg.1
    exact hL.1.trans (neg_le_neg (Real.log_le_log h hh))
  · have H := calibrated_grid_error _ _ N r hN hp.2 hn hr.1 hr.2 he (w i) (hw i).1 (hw i).2.2
    rw [hz] at H
    exact H

end PN4.Certificate

