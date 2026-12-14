module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! PN4 in dimension five. The last three definitions are the propositions to be proved. -/
@[expose] public noncomputable section
open scoped ComplexOrder
namespace PN4

abbrev I5 := Fin 5
abbrev Vec := I5 → ℂ
abbrev Mat := Matrix I5 I5 ℂ

def omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)

/-- `none` denotes the computational basis. -/
def col : Option I5 → I5 → Vec
  | none, k, x => if x = k then 1 else 0
  | some a, k, x => omega ^ ((a.val * x.val ^ 2 + k.val * x.val) % 5) / (Real.sqrt 5 : ℂ)

def IsDensity (ρ : Mat) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

def prob (ρ : Mat) (b : Option I5) (j : I5) : ℝ :=
  (∑ x, ∑ y, star (col b j x) * ρ x y * col b j y).re

def eta (p : ℝ) : ℝ := -p * Real.log p / Real.log 2
def S (ρ : Mat) : ℝ := ∑ b : Option I5, ∑ j, eta (prob ρ b j)
def h₂ (p : ℝ) : ℝ := eta p + eta (1 - p)
def V5 : ℝ := 6 + 5 * h₂ ((5 + Real.sqrt 5) / 10)

def projector (c : Vec) : Mat := fun x y => c x * star (c y)
def candidate (b : Option I5) (j k l : I5) : Vec :=
  fun x => (col b j x - omega ^ l.val * col b k x) / (Real.sqrt 2 : ℂ)
def family : Set Mat :=
  {ρ | ∃ b j k l, j < k ∧ ρ = projector (candidate b j k l)}

def GlobalBound : Prop := ∀ ρ, IsDensity ρ → V5 ≤ S ρ
def EqualityClassification : Prop := ∀ ρ, IsDensity ρ → (S ρ = V5 ↔ ρ ∈ family)
def EqualityCount : Prop := Set.ncard {ρ : Mat | IsDensity ρ ∧ S ρ = V5} = 300

end PN4

