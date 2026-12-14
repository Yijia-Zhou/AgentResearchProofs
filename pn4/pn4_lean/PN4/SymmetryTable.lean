import PN4.EqualityTable
import PN4.Chart

namespace PN4.Symmetry
open PN4.Equality

inductive Op where
  | phase (a k : I5)
  | affine (s : Fin 4) (t : I5)
  | fourier

def Mscale (x : Fin 4) : I5 := x.succ
def inv5 : I5 → I5 := ![0,1,3,2,4]
def phaseId (a k n : I5) := a*n*n+k*n

/-- Every kernel entry has the single denominator √5. -/
def kernel : Op → I5 → I5 → Cy
  | .phase a k, x, y => if x = y then mul radical (root (phaseId a k x)) else scalar 0
  | .affine s t, x, y => if y = Mscale s*x+t then radical else scalar 0
  | .fourier, x, y => root (x*y)

def scaledCol (d : Fin 6) (n x : I5) :=
  match basis d with
  | none => if x=n then radical else scalar 0
  | some a => bare (some a) n x

def targetBasis (op : Op) (d : Fin 6) : Fin 6 :=
  match op, basis d with
  | .phase _ _, none | .affine _ _, none => 0
  | .phase a _, some v => (v+a).succ
  | .affine s _, some v => (v*Mscale s*Mscale s).succ
  | .fourier, none => (0:I5).succ
  | .fourier, some v => if v=0 then 0 else (-inv5 (4*v)).succ

def targetIndex (op : Op) (d : Fin 6) (n : I5) : I5 :=
  match op, basis d with
  | .phase _ _, none => n
  | .phase _ k, some _ => n+k
  | .affine s t, none => (n-t)*inv5 (Mscale s)
  | .affine s t, some v => (2*v*t+n)*Mscale s
  | .fourier, none => n
  | .fourier, some v => if v=0 then -n else -n*inv5 (2*v)

def phaseIndex (op : Op) (d : Fin 6) (n : I5) : I5 :=
  match op, basis d with
  | .phase a k, none => phaseId a k n
  | .affine _ t, some v => phaseId v n t
  | .fourier, some v => -n*n*inv5 (4*v)
  | _, _ => 0

def negativeSign (op : Op) (d : Fin 6) : Bool :=
  match op,basis d with
  | .fourier,some v => v == 2 || v == 3
  | _,_ => false

def integerPhase (op : Op) (d : Fin 6) (n : I5) : Cy :=
  smul (if negativeSign op d then -1 else 1) (root (phaseIndex op d n))

def agrees (op : Op) (d : Fin 6) (n x : I5) : Prop :=
  sum5 (fun y => mul (kernel op x y) (scaledCol d n y)) =
  mul radical (mul (integerPhase op d n) (scaledCol (targetBasis op d) (targetIndex op d n) x))
instance (op : Op) (d : Fin 6) (n x : I5) : Decidable (agrees op d n x) :=
  inferInstanceAs (Decidable (_ = _))

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem all_agree (op : Op) : ∀ d n x, agrees op d n x := by
  cases op with
  | phase a k => exact (by decide +kernel : ∀ a k d n x, agrees (.phase a k) d n x) a k
  | affine s t => exact (by decide +kernel : ∀ s t d n x, agrees (.affine s t) d n x) s t
  | fourier => decide +kernel

theorem basis_bijective (op : Op) : Function.Bijective (targetBasis op) := by
  cases op with
  | phase a k => exact (by decide +kernel : ∀ a k, Function.Bijective (targetBasis (.phase a k))) a k
  | affine s t => exact (by decide +kernel : ∀ s t, Function.Bijective (targetBasis (.affine s t))) s t
  | fourier => decide +kernel

theorem index_bijective (op : Op) (d : Fin 6) : Function.Bijective (targetIndex op d) := by
  cases op with
  | phase a k => exact (by decide +kernel : ∀ a k d, Function.Bijective (targetIndex (.phase a k) d)) a k d
  | affine s t => exact (by decide +kernel : ∀ s t d, Function.Bijective (targetIndex (.affine s t) d)) s t d
  | fourier => exact (by decide +kernel : ∀ d, Function.Bijective (targetIndex .fourier d)) d
end PN4.Symmetry
