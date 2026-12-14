import Std

namespace PN4.LogGrid
def D : Int := 145568097675
def numerator (a b : Int) : Nat → Int
  | 0 => 0
  | n+1 => b^2*numerator a b n + 2*(D/(2*(n:Int)+1))*a^(2*n+1)*b

def den (a b : Int) := D*b^30*(b^2-a^2)
def low (a b : Int) := numerator a b 15 * (b^2-a^2)
def high (a b : Int) := low a b + 2*D*a^31*b

def valid (ix : Nat) (v : Int) : Bool :=
  let k := (262144/ix).log2
  let d : Int := ix * (2:Int)^k
  let a := 262144-d
  let b := 262144+d
  decide (0 < ix ∧ 0 < d ∧ d ≤ 262144 ∧
    v * den 1 3 * den a b ≤ 1048576*((k:Int)*low 1 3*den a b + low a b*den 1 3) ∧
    1048576*((k:Int)*high 1 3*den a b + high a b*den 1 3) < (v+2)*den 1 3*den a b)




/-- Fixed-width entries indexed in constant-size bundles. Out-of-domain access yields zero. -/
def valueAt (words : Array Nat) (j : Nat) : Int :=
  let w := words[j/128]?.getD 0
  ((w >>> (24*(j%128))) % 16777216 : Nat)

def blockCheck (first : Nat) (words : Array Nat) : Bool :=
  (List.range 2048).all (fun j => valid (first+j) (valueAt words j))

end PN4.LogGrid
