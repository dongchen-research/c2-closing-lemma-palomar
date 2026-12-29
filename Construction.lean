module

public import Retain
public import ParameterChoice
public import NominalSwitch

@[expose] public section
/-! All inputs of the dynamical argument for one independent real tuple. -/
namespace Closing.Analytic
open C2.Transfer.Nominal
theorem construction :
    ∃ (Δ : ℝ) (des : Design) (fig : @OvalData des),
      0 < Δ ∧ 100*Δ < 1/10000 ∧ @CarryImprovement.Separated des Δ ∧
      Nonempty (@Switch.Data des fig Δ) := by
  obtain ⟨Δ,x,des,hΔ,he,hsep,H,hi,ht,hr,hd,hs,ho,hP⟩ :=
    choose_parameters Stable persists
  letI : Design := des
  have hg := hP des H hd hr hs ho
  exact ⟨Δ,des,ExplicitOval.data (x .g) (x .del),hΔ,he,hsep,switch_of_geometric H hi hg ht hr⟩

#print axioms construction
end Closing.Analytic
