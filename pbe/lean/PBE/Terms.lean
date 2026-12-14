module

public import PBE.Base

@[expose] public section

noncomputable section
namespace PBE

/-- Coefficient in the product identity E Y = j Y, including Y = 0. -/
def j (r : ℝ) := -1 - g1 r
def m (r s : ℝ) := weight (Y r s)
def w (r s : ℝ) := weight (Z r s)
def b (r s : ℝ) := P1 r + j r * (1 + m r s)
def bDot (r s : ℝ) := P2 r - g2 r * (1 + m r s) + (j r)^2 * m r s * comp (Y r s)

def t1 (r s : ℝ) := g1 r - w r s * b r s
def t2 (r s : ℝ) := g2 r - w r s * (bDot r s + comp (Z r s) * (b r s)^2)
def W (r s : ℝ) := weight (T r s)
def F1 (r s : ℝ) := W r s * t1 r s
def F2 (r s : ℝ) := W r s * (t2 r s + comp (T r s) * (t1 r s)^2)
def qStable (r s : ℝ) := C * (2 * F r s + 3 * F1 r s + F2 r s)

end PBE
