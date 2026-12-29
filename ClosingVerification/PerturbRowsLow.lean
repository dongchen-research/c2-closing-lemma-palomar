module

public import ClosingVerification.NominalRound

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Interval-coordinate hypotheses for the perturbed low maps. -/
noncomputable section
namespace Closing.Fold.Perturb
open DigitsReal

abbrev Arcs := Fin 3 → Fin 4 → ℝ → ℝ

/-- The wide interval controls matching. The smaller interval controls
the actual visits and all arguments of the comparison row. The shift
constant C is fixed before H. The derivative constant B may depend on H. -/
structure Low (s τ C H B : ℝ) (f : Arcs) : Prop where
  wide : ∀ (i : Fin 3) (j : Fin 4) (x : ℝ), |x-digit j| ≤ τ →
    ContDiffAt ℝ 2 (f i j) x ∧ |deriv (f i j) x| ≤ 21/20
  tight : ∀ (i : Fin 3) (j : Fin 4) (x : ℝ), |x-digit j| ≤ H*s →
    |f i j x-x| ≤ C*s ∧ |deriv (f i j) x-1| ≤ B*s^3 ∧
      |deriv (deriv (f i j)) x| ≤ B*s^2

end Closing.Fold.Perturb

