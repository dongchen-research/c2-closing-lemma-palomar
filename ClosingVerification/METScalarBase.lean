module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
/-! An upper exponential rate in both time directions, with arbitrary
subexponential loss and a single constant valid for all integer times. -/
noncomputable section
namespace Closing.MET

def growth (x : ℤ → ℝ) (l : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ,
    |x n| ≤ C * Real.exp (l * n + ε * |(n : ℝ)|)

end Closing.MET
