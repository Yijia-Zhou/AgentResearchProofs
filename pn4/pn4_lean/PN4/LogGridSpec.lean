import PN4.LogGridCore
import PN4.CertificateLog

namespace PN4.LogGrid
open PN4.Certificate

private theorem odd_exact (n : Nat) (hn : n < 15) :
    (D/(2*(n:Int)+1))*(2*(n:Int)+1)=D :=
  (by decide +kernel : ∀ i : Fin 15, (D/(2*(i.val:Int)+1))*(2*(i.val:Int)+1)=D) ⟨n,hn⟩

private theorem poly_scaled (a b : Int) (hb : b ≠ 0) (n : Nat) (hn : n ≤ 15) :
    (numerator a b n : ℚ) = D * (b:ℚ)^(2*n) * logPoly ((a:ℚ)/b) n := by
  induction n with
  | zero => simp [numerator,logPoly]
  | succ n ih =>
    have h := ih (by omega)
    have hd : (↑(D/(2*(n:Int)+1)) : ℚ)*(2*(n:ℚ)+1)=D := by exact_mod_cast odd_exact n (by omega)
    simp only [numerator, logPoly, Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,h,div_pow,
      Nat.mul_succ, pow_add]
    field_simp [show (b:ℚ)≠0 by exact_mod_cast hb, show 2*(n:ℚ)+1≠0 by positivity]
    ring_nf at *
    grind

private theorem bounds_scaled {a b : Int} (ha : 0 ≤ a) (hab : a < b) (r : ℚ)
    (hr : (r-1)/(r+1) = (a:ℚ)/b) :
    0 < den a b ∧ (low a b:ℚ) = logLower r 15 * den a b ∧
      (high a b:ℚ) = logUpper r 15 * den a b := by
  have hb := ha.trans_lt hab
  have hd : 0 < b^2-a^2 := by nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < b+a by omega)]
  have hD : (0:Int) < D := by decide
  constructor
  · unfold den; positivity
  have hlow : (low a b:ℚ) = logLower r 15 * den a b := by
    unfold low den logLower
    rw [hr]
    push_cast
    rw [poly_scaled a b hb.ne' 15 (by decide)]
    ring
  refine ⟨hlow,?_⟩
  unfold high
  push_cast
  rw [hlow,logUpper,hr,add_mul]
  congr 1
  unfold den
  push_cast
  have hcast : (b:ℚ)^2-(a:ℚ)^2 ≠ 0 := by exact_mod_cast hd.ne'
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [div_pow,div_pow,show (1:ℚ)-(a:ℚ)^2/b^2=((b:ℚ)^2-a^2)/b^2 by field_simp]
  field_simp [hcast,hb']

theorem valid_sound {ix : Nat} {v : Int} (ok : valid ix v = true) :
    logCalibrated ⟨ix,v⟩ = true := by
  let k := (262144/ix).log2
  let d : Int := ix*2^k
  let a := 262144-d
  let b := 262144+d
  let r : ℚ := 262144 / (d:ℚ)
  obtain ⟨hi,hd,hK,hlo,hhi⟩ := of_decide_eq_true ok
  change 0 < d at hd
  change d ≤ 262144 at hK
  have hb : a < b := by dsimp [a,b];omega
  have ha : 0 ≤ a := by dsimp [a];omega
  have hpos : (0:ℚ)<d := by exact_mod_cast hd
  have hq : (r-1)/(r+1) = (a:ℚ)/b := by
    dsimp [r,a,b];push_cast
    field_simp [show (262144:ℚ)+(d:ℚ) ≠ 0 by positivity]
  obtain ⟨dpos,lo,up⟩ := bounds_scaled ha hb r hq
  obtain ⟨qpos,lo2,up2⟩ := bounds_scaled (a:=1) (b:=3) (by decide) (by decide) 2 (by norm_num)
  have dx : (0:ℚ) < den a b := by exact_mod_cast dpos
  have qx : (0:ℚ) < den 1 3 := by exact_mod_cast qpos
  have hLo := (Int.cast_le (R:=ℚ)).mpr hlo
  have hHi := (Int.cast_lt (R:=ℚ)).mpr hhi
  change (↑(v*den 1 3*den a b):ℚ) ≤ ↑(1048576*((k:Int)*low 1 3*den a b+low a b*den 1 3)) at hLo
  change (↑(1048576*((k:Int)*high 1 3*den a b+high a b*den 1 3)):ℚ) < ↑((v+2)*den 1 3*den a b) at hHi
  push_cast at hLo hHi
  rw [lo,lo2] at hLo
  rw [up,up2] at hHi
  have H₁ : (v:ℚ)/1048576 ≤ (k:ℚ)*logLower 2 15 + logLower r 15 := by
    apply le_of_mul_le_mul_right (a := (den 1 3:ℚ)*den a b) _ (mul_pos qx dx)
    linarith only [hLo]
  have H₂ : (k:ℚ)*logUpper 2 15 + logUpper r 15 < (v:ℚ)/1048576+2/1048576 := by
    apply lt_of_mul_lt_mul_right (a := (den 1 3:ℚ)*den a b) _ (mul_nonneg qx.le dx.le)
    linarith only [hHi]
  have sh : shift ⟨ix,v⟩ = k := by simp [shift,K,k]
  have actual : ((K:ℚ) / ((ix:ℚ)*2^k)) = r := by simp [r,d,K]
  have hr : 1 ≤ r := (one_le_div hpos).mpr (by exact_mod_cast hK)
  simpa [logCalibrated,sh,actual, B,show (0:Int) < ix by exact_mod_cast hi,hr,H₁,H₂]

theorem block_sound {first : Nat} {words : Array Nat} (h : blockCheck first words = true)
    {j : Nat} (hj : j < 2048) :
    logCalibrated ⟨first+j,valueAt words j⟩ = true :=
  valid_sound (List.all_eq_true.mp h j (List.mem_range.mpr hj))

/-- Lookup across 8 groups of 16 blocks. Each block proves the 2048 checks
for its consecutive one-based input interval. -/
theorem calibrated_of_blocks (gdata : Nat → Nat → Array Nat)
    (groups : ∀ (g : Fin 8) (j : Fin 16),
      blockCheck (1+2048*(16*g.val+j.val)) (gdata g.val j.val) = true)
    (ix : Nat) (hi₁ : 1 ≤ ix) (hi₂ : ix ≤ 262144) :
    logCalibrated ⟨ix,valueAt (gdata ((ix-1)/32768) (((ix-1)/2048)%16)) ((ix-1)%2048)⟩ = true := by
  let n := ix-1
  let g : Fin 8 := ⟨n/32768,by dsimp [n];omega⟩
  let j : Fin 16 := ⟨(n/2048)%16,Nat.mod_lt _ (by decide)⟩
  have h := block_sound (groups g j) (Nat.mod_lt n (by decide : 0 < 2048))
  have index : 1+2048*(16*g.val+j.val) + n%2048 = ix := by
    dsimp [g,j,n]
    omega
  rw [← Nat.cast_add,index] at h
  exact h

#print axioms valid_sound
end PN4.LogGrid





