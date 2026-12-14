import PN4.CertificateDomain
import PN4.ChartReduction

noncomputable section
namespace PN4.Certificate.Domain

theorem chart_probability (x : Fin 8 → ℝ) (b : Option I5) (j : I5) :
    prob (chartState x) b j = Complex.normSq (amp (col b j) (chart x)) / Certificate.mass x := by
  rw [chartState,normalized_prob (chartVec x) (b,j)]
  have ham : amplitudes (chartVec x) (b,j) = amp (col b j) (chart x)/16384 := by
    simp [amplitudes,amp,chartVec,mul_div_assoc',← Finset.sum_div]
  have hm : PN4.mass (chartVec x) = Certificate.mass x / 268435456 := by
    norm_num [PN4.mass,Certificate.mass,chartVec,map_div₀,← Finset.sum_div,Complex.normSq_ofNat]
  rw [ham,hm,map_div₀]
  norm_num
  ring

private theorem coordinate (x : Fin 8 → ℝ) (j : Fin 4) :
    Complex.normSq (chart x j.succ) = coordSq x j := by
  fin_cases j <;> simp [chart,coordSq,ri,ii,Complex.normSq_apply,_root_.sq]

private theorem four (x : Fin 8 → ℝ) :
    Complex.normSq (amp (col none 4) (chart x)) = coordSq x 3 := by
  simp [amp,col,apply_ite,ite_mul]
  exact coordinate x 3

theorem eligible_of_chart {x : Fin 8 → ℝ} (ha : PN4.admissible x)
    (hsmall : prob (chartState x) none 4 < 1/49) : Eligible x := by
  obtain ⟨hd,h₁,h₂,hmin⟩ := ha
  have hN := mass_pos x
  constructor
  · intro i
    have h := hd i.succ
    change Complex.normSq (chart x i.castSucc.succ / 16384) ≤ 1 at h
    rw [map_div₀,coordinate] at h
    norm_num at h ⊢
    linarith
  · intro i
    fin_cases i
    · have H := h₁.2
      norm_num [chartVec,chart,Complex.div_ofNat_re,Complex.div_ofNat_im,abs_div,ri,ii] at H ⊢
      linarith
    · have H := h₂.2
      norm_num [chartVec,chart,Complex.div_ofNat_re,Complex.div_ofNat_im,abs_div,ri,ii] at H ⊢
      linarith
  · intro b k
    have H := hmin b k
    rw [chart_probability,chart_probability,four] at H
    exact (div_le_div_iff_of_pos_right hN).mp H
  · rw [chart_probability,four,div_lt_div_iff₀ hN (by norm_num : (0:ℝ)<49)] at hsmall
    rw [mass_eq] at hsmall
    norm_num [coordSq,ri,ii,Fin.sum_univ_succ] at hsmall ⊢
    linarith

#print axioms eligible_of_chart
end PN4.Certificate.Domain
