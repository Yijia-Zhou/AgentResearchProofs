import PN4.Caps
import PN4.LocalCapInteger
import PN4.ChartReduction

noncomputable section
set_option maxHeartbeats 1600000
namespace PN4

theorem normalized_smul (s : ℂ) (hs : s ≠ 0) (z : Vec) :
    normalized (s • z) = normalized z := by
  have h : Complex.normSq s ≠ 0 := by simpa using hs
  have hh : (Complex.normSq s : ℂ) ≠ 0 := by exact_mod_cast h
  ext x y
  simp only [normalized,mass_scalar,projector,Matrix.smul_apply,smul_eq_mul,Pi.smul_apply,
    Complex.ofReal_mul,star_mul]
  rw [Complex.normSq_eq_conj_mul_self]
  by_cases hm : mass z = 0
  · simp [hm]
  · have hms : (mass z : ℂ) ≠ 0 := by exact_mod_cast hm
    have hss : star s ≠ 0 := by simpa using hs
    simp only [Complex.star_def] at *
    field_simp

private def unitChart (x : Fin 8 → ℝ) : Vec :=
  (Real.sqrt (Certificate.mass x) : ℂ)⁻¹ • Certificate.chart x

private theorem unit_mass (x) : mass (unitChart x) = 1 := by
  have hn := Certificate.mass_pos x
  change mass ((Real.sqrt (Certificate.mass x) : ℂ)⁻¹ • Certificate.chart x) = 1
  rw [mass_scalar]
  change Complex.normSq _ * Certificate.mass x = 1
  simp [Complex.normSq_ofReal, ← sq, Real.sq_sqrt hn.le, hn.ne']

private theorem state_unit (x) : chartState x = projector (unitChart x) := by
  have hc : chartVec x = (16384:ℂ)⁻¹ • Certificate.chart x := by funext j; simp [chartVec,div_eq_mul_inv,mul_comm]
  have hs : (Real.sqrt (Certificate.mass x) : ℂ)⁻¹ ≠ 0 := by
    apply inv_ne_zero; exact_mod_cast (Real.sqrt_pos.2 (Certificate.mass_pos x)).ne'
  rw [chartState,hc,normalized_smul _ (by norm_num)]
  have h := normalized_smul _ hs (Certificate.chart x)
  change normalized (unitChart x) = _ at h
  rw [← h,normalized,unit_mass]; simp

private theorem unit_overlap_eq (x) (c : Vec) :
    Complex.normSq (amp c (unitChart x)) = Certificate.overlap c x := by
  rw [unitChart,amp_scalar,map_mul,map_inv₀,Complex.normSq_ofReal,← sq,
    Real.sq_sqrt (Certificate.mass_pos x).le]
  unfold Certificate.overlap amp; ring

theorem capLeaf_strict {x : Fin 8 → ℝ} (l : Equality.Label)
    (ht : 1-Certificate.overlap (Local.CapBoxes.ray l) x ≤ 1/90) (hf : chartState x ∉ family) :
    V5 < S (chartState x) := by
  let b := Equality.basis l.1
  let j := (Equality.pair l.2.1).1
  let k := (Equality.pair l.2.1).2
  let c := candidate b j k l.2.2
  have hjk : j < k := (by decide : ∀ i, (Equality.pair i).1 < (Equality.pair i).2) l.2.1
  have hh : 1-Complex.normSq (amp c (unitChart x)) ≤ 1/90 := by
    rw [unit_overlap_eq]; exact ht
  have hl := closed_cap b j k l.2.2 hjk _ (unit_mass x) hh
  have hneq : projector (unitChart x) ≠ projector c := by
    intro he; apply hf; exact ⟨b,j,k,_,hjk,(state_unit x).trans he⟩
  have hn := cauchy_mass c (unitChart x)
  rw [show mass c = 1 from candidate_mass b j k _ hjk,unit_mass,one_mul] at hn
  have hlt : Complex.normSq (amp c (unitChart x)) < 1 := hn.lt_of_ne
    (fun e => hneq (unit_overlap (unit_mass x) (candidate_mass b j k _ hjk) e))
  change _ ≤ (S (projector (unitChart x))-V5)*Real.log 2 at hl
  rw [state_unit]
  have hpos : 0 < (S (projector (unitChart x))-V5)*Real.log 2 :=
    lt_of_lt_of_le (mul_pos (by norm_num) (sub_pos.mpr hlt)) hl
  linarith only [pos_of_mul_pos_left hpos (Real.log_pos (by norm_num)).le]

end PN4


