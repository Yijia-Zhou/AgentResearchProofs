import PN4.Equality

namespace PN4.Equality

def size : Option I5 → Int | none => 1 | some _ => 5
noncomputable def den (b : Option I5) : ℂ := ↑(Real.sqrt (size b : ℝ))

def scalar (i : Int) : Cy := ⟨i,0,0,0⟩
@[simp] theorem ev_scalar (i : Int) : ev (scalar i) = ↑i := by simp [scalar,ev]

def bare : Option I5 → I5 → I5 → Cy
  | none, n, x => if x = n then scalar 1 else scalar 0
  | some a, n, x => root ⟨(a.val*x.val^2+n.val*x.val)%5, Nat.mod_lt _ (by decide)⟩

theorem col_formula (b : Option I5) (n x : I5) : col b n x = ev (bare b n x) / den b := by
  cases b with
  | none => by_cases h : x = n <;> simp [bare,den,col,size,h]
  | some a => simp [bare,den,col,size]

def coord (b : Option I5) (j k l x : I5) : Cy :=
  sub (bare b j x) (mul (root l) (bare b k x))

theorem candidate_formula (b : Option I5) (j k l x : I5) :
    candidate b j k l x = ev (coord b j k l x) / (den b * ↑(Real.sqrt 2)) := by
  simp [candidate,coord,col_formula,div_eq_mul_inv]
  ring

def sum5 (f : I5 → Cy) : Cy := add (add (add (add (f 0) (f 1)) (f 2)) (f 3)) (f 4)

@[simp] theorem ev_sum5 (f : I5 → Cy) : ev (sum5 f) = ∑ x, ev (f x) := by
  simp [sum5,Fin.sum_univ_succ,add_assoc]

def numerator (b : Option I5) (j k l : I5) (d : Option I5) (n : I5) : Cy :=
  let a := sum5 fun x => mul (conj (bare d n x)) (coord b j k l x)
  mul a (conj a)

theorem den_sq (b : Option I5) : den b ^ 2 = ↑(size b) := by
  cases b <;> norm_num [den,size, ← Complex.ofReal_pow]

private theorem den_star (b : Option I5) : star (den b) = den b := by simp [den]

theorem prob_pure (c : Vec) (d : Option I5) (n : I5) :
    prob (projector c) d n =
      ((∑ x, star (col d n x) * c x) * star (∑ x, star (col d n x) * c x)).re := by
  unfold prob projector
  congr 1
  simp only [star_sum,star_mul,star_star,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

theorem prob_formula (b : Option I5) (j k l : I5) (d : Option I5) (n : I5) :
    prob (projector (candidate b j k l)) d n =
      (ev (numerator b j k l d n)).re / (2 * (size b : ℝ) * (size d : ℝ)) := by
  rw [prob_pure]
  simp only [numerator, ev_mul, ev_conj, ev_sum5, col_formula, candidate_formula]
  have h (x : I5) : star (ev (bare d n x) / den d) *
      (ev (coord b j k l x) / (den b * ↑(Real.sqrt 2))) =
      (star (ev (bare d n x)) * ev (coord b j k l x)) /
        (den b * den d * ↑(Real.sqrt 2)) := by
    rw [star_div₀,den_star]
    ring
  simp_rw [h]
  rw [← Finset.sum_div]
  let v := ∑ x, star (ev (bare d n x)) * ev (coord b j k l x)
  change (v / _ * star (v / _)).re = (v * star v).re / _
  rw [star_div₀]
  simp only [star_mul,den_star,Complex.star_def,Complex.conj_ofReal]
  rw [div_mul_div_comm]
  have hd : den b * den d * (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (den d * den b)) =
      ↑(2*(size b : ℝ)*(size d : ℝ)) := by
    push_cast
    rw [show den b * den d * (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (den d * den b)) =
        (Real.sqrt 2 : ℂ)^2 * den b^2 * den d^2 by ring, den_sq, den_sq]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [hd, Complex.div_ofReal_re]

end PN4.Equality

