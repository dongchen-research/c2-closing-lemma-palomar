module

public import ClosingVerification.PerturbImplicitWide
public import ClosingVerification.PerturbRowsWideRule

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Reduction of the main theorem to normalized estimates for the
two actual oriented boundary problems and the matching switch. -/
noncomputable section
namespace Closing.Fold.Perturb
open Filter Set Topology Global Local Filtration
set_option maxHeartbeats 1450000
variable {Δ b : ℝ} {d : Switch.Data Δ}

theorem supply_round_inputs (hb : 0 < b) (hb' : b < 1/100) (hΔ : 0 < Δ)
    (hΔ' : 2*Δ ≤ 1/1024)
    (h : ∀ᶠ R : ℝ in atTop, ∀ K : Set Concrete.V, IsCompact K →
      ∀ δ : ℝ, Tolerance (equations d) K δ → Supply d b R δ K) : RoundInputs d := by
  apply wide_round_inputs hb hb' hΔ hΔ'
  filter_upwards [h] with R hR K hK δ hδ
  exact (hR K hK δ hδ).wide hb hb' hΔ (by linarith)

end Closing.Fold.Perturb
