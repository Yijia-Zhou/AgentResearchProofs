import PN4.LocalReference
import PN4.CertificateGeometry

noncomputable section
namespace PN4.Local
open PN4.Equality CapMatrix

def residual (c z : Vec) : Vec := fun j => z j - amp c z * c j
private theorem residual_mass (c z : Vec) (hc : mass c = 1) :
    mass (residual c z) = mass z - Complex.normSq (amp c z) := by
  let a := amp c z
  have e : (∑ i, star (z i)*c i) = star a := by simp [a,amp,star_sum,mul_comm]
  have h (i : I5) : star (residual c z i)*residual c z i =
      star (z i)*z i - a*(star (z i)*c i) - star a * (star (c i)*z i) + (star a*a)*(star (c i)*c i) := by
    unfold residual
    simp only [star_sub,star_mul]
    dsimp [a]
    ring
  have em (z : Vec) : (mass z:ℂ) = ∑ i, star (z i)*z i := by
    simp [mass, Complex.normSq_eq_conj_mul_self]
  have H : (mass (residual c z):ℂ) = (mass z : ℂ) - (Complex.normSq a:ℂ) := by
    rw [em,Finset.sum_congr rfl (fun i _ => h i)]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,←em,←em,hc,e]
    change _ - _ - star a * a + _ = _
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [Complex.ofReal_one,mul_one,Complex.star_def]
    ring
  exact_mod_cast H

private theorem residual_add (c z u : Vec) :
    residual c (z+u) = residual c z + residual c u := by
  have he : amp c (z+u) = amp c z+amp c u := by simp [amp,mul_add,Finset.sum_add_distrib]
  funext j
  simp [residual, he, add_mul]
  ring

private theorem triangle (z u : Vec) : Real.sqrt (mass (z+u)) ≤ Real.sqrt (mass z)+Real.sqrt (mass u) := by
  have hn (z : Vec) : ‖(WithLp.toLp 2 z : EuclideanSpace ℂ I5)‖ = Real.sqrt (mass z) := by
    rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 z : EuclideanSpace ℂ I5)), EuclideanSpace.norm_sq_eq]
    simp [mass, Complex.sq_norm]
  rw [← hn,←hn,←hn]
  exact norm_add_le (WithLp.toLp 2 z) (WithLp.toLp 2 u)

/-- Closed-box cap criterion in squared geometry only. The centre can be any unit
vector. U and H bound midpoint perpendicular distance and coordinate radius. -/
theorem cap_geometry {c m x : Vec} (hc : mass c = 1) {U H L : ℝ}
    (hu : mass m - Complex.normSq (amp c m) ≤ U^2)
    (hh : mass (x-m) ≤ H^2) (hl : L ≤ mass x)
    (hU : 0 ≤ U) (hH : 0 ≤ H) (hm : 0 < mass x) (hr : 90*(U+H)^2 ≤ L) :
    0 ≤ 1 - Complex.normSq (amp c x)/mass x ∧ 1-Complex.normSq (amp c x)/mass x ≤ 1/90 := by
  have hNN (z : Vec) : 0 ≤ mass z := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  have hmid := (Real.sqrt_le_iff).2 ⟨hU,(residual_mass c m hc).symm ▸ hu⟩
  have hv := (Real.sqrt_le_iff).2 ⟨hH, hh⟩
  have hd := Real.sqrt_le_sqrt (show mass (residual c (x-m)) ≤ mass (x-m) by
    rw [residual_mass _ _ hc]; linarith [Complex.normSq_nonneg (amp c (x-m))])
  have he : residual c x = residual c m+residual c (x-m) := by
    rw [←residual_add,add_sub_cancel]
  have htop := (triangle (residual c m) (residual c (x-m))).trans (add_le_add hmid (hd.trans hv))
  rw [←he] at htop
  have Hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htop 2
  rw [Real.sq_sqrt (hNN _),residual_mass _ _ hc] at Hsq
  have hlower := hNN (residual c x)
  rw [residual_mass _ _ hc] at hlower
  constructor
  · rw [sub_nonneg,div_le_iff₀ hm]
    linarith
  · rw [sub_le_comm,le_div_iff₀ hm]
    linarith

end PN4.Local


