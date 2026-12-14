import PN4.Sector
import PN4.AnalyticLeaf

namespace PN4
noncomputable section

def ticksOf (z : Vec) : Fin 8 → ℝ :=
  ![(z 1).re*16384, (z 1).im*16384, (z 2).re*16384, (z 2).im*16384,
    (z 3).re*16384, (z 3).im*16384, (z 4).re*16384, (z 4).im*16384]

theorem chart_ticksOf (z : Vec) (hz : z 0 = 1) :
    Certificate.chart (ticksOf z) = (16384 : ℂ) • z := by
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [Certificate.chart,ticksOf,hz] <;> ring

private theorem unit_bounds (u : ℂ) (h : Complex.normSq u ≤ 1) :
    |u.re| ≤ 1 ∧ |u.im| ≤ 1 := by
  rw [Complex.normSq_apply] at h
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg u.re, sq_nonneg u.im]

private theorem sector_bound (u : ℂ) (hn : Complex.normSq u ≤ 1) (hs : inSector u) : |u.im| ≤ 5/8 := by
  have h := hs.2
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ 4*|u.im|) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hs.1)).mpr h
  rw [mul_pow, sq_abs] at hsq
  rw [Complex.normSq_apply] at hn
  nlinarith only [hsq,hn,sq_abs u.im,abs_nonneg u.im]

/-- Put the selected and phase-normalized representative in the certificate's
actual eight closed intervals. The strict 1/49 test bounds the last disk. -/
theorem root_contains (z : Vec) (hz : z 0=1)
    (h₁ : Complex.normSq (z 1) ≤ 1) (h₂ : Complex.normSq (z 2) ≤ 1)
    (h₃ : Complex.normSq (z 3) ≤ 1) (s₁ : inSector (z 1)) (s₂ : inSector (z 2))
    (hi : 0 ≤ (z 1).im) (hsmall : prob (normalized z) none 4 < 1/49) :
    Certificate.contains Certificate.root (ticksOf z) := by
  have hp := normalized_prob z (none,4)
  have hread : amplitudes z (none,4) = z 4 := by simp [amplitudes,amp,col,apply_ite,ite_mul]
  rw [hread] at hp
  rw [hp] at hsmall
  have hn : 0 < mass z := Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _) ⟨0,Finset.mem_univ _,by simp [hz]⟩
  have hmass : mass z = 1+Complex.normSq (z 1)+Complex.normSq (z 2)+
      Complex.normSq (z 3)+Complex.normSq (z 4) := by
    simp [mass, Fin.sum_univ_succ, hz]; ring
  have hf := (div_lt_iff₀ hn).1 hsmall
  rw [hmass] at hf
  have hh : Complex.normSq (z 4) < 1/12 := by linarith
  rw [Complex.normSq_apply] at hh
  have hr4 : |(z 4).re| ≤ 37/128 := by nlinarith [sq_abs (z 4).re, sq_nonneg (z 4).im,abs_nonneg (z 4).re]
  have hi4 : |(z 4).im| ≤ 37/128 := by nlinarith [sq_abs (z 4).im, sq_nonneg (z 4).re,abs_nonneg (z 4).im]
  obtain ⟨r1,_⟩ := unit_bounds _ h₁
  obtain ⟨r2,_⟩ := unit_bounds _ h₂
  obtain ⟨r3,i3⟩ := unit_bounds _ h₃
  have i1 := sector_bound _ h₁ s₁
  have i2 := sector_bound _ h₂ s₂
  have p1 := s₁.1
  have p2 := s₂.1
  simp only [abs_le] at hr4 hi4 r1 r2 r3 i3 i1 i2
  intro i
  fin_cases i <;> norm_num [ticksOf,Certificate.root,Certificate.J,List.getD] <;> constructor <;> linarith

end
end PN4

