module

public import ClosingVerification.DigitsReal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import ClosingVerification.Infinity

@[expose] public section
noncomputable section
namespace Closing
open DigitsReal Filter Topology Asymptotics
open scoped ContDiff
namespace Concrete
abbrev U := EuclideanSpace ℝ (Fin 13)
abbrev Z := EuclideanSpace ℝ (Fin 2)
abbrev V := Infinity.Variables Z U
end Concrete
namespace Rank
abbrev T := ℝ × ℝ × ℝ
abbrev B := T × T × T
end Rank
namespace Homogeneous
abbrev Out := Rank.B × Rank.T
end Homogeneous

namespace Quadrics
abbrev Kind := Fin 3
variable [des : Design]
def X₀ (d : Kind) := digit d.castSucc
def Y₀ (d : Kind) := digit d.succ
def q (d : Kind) := width d.castSucc
def p (d : Kind) := width d.succ
def lam := des.lam⁻¹
def ell := des.C 3 - des.C 0
def mid := -des.C 0 / ell
def M₁ (a b : ℝ) := (a + lam*b) / ell
def M₂ (a b : ℝ) := (lam*a + b) / ell
end Quadrics
end Closing
