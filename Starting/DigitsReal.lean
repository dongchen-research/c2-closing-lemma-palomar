module


public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Lemma 2.1. The span and the quotient are real vector spaces. -/
namespace Starting.DigitsReal
open Module
noncomputable section

abbrev V := Fin 4 → ℝ
def digit : V := ![0, 1/8, 1/2, 1]
def width : V := ![1, 102/101, 102/101, 1]
def centered (i : Fin 4) : ℝ := digit i - 13/32
def kappa (i : Fin 4) : ℝ := (centered i * (1 + centered i ^ 2) ^ 2)⁻¹
end
end Starting.DigitsReal
