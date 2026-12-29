module

public import ClosingVerification.FiberRecover
public import ClosingVerification.CenterJoint

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The spatial two-jet of the perturbed map in either affine chart
varies continuously with both the diffeomorphism and the input point.
The ambient extension is only used at embedded sphere points. -/
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Closing.Local.Escape
open Global

theorem joint_chart (q j : Bool) (x : Model) (g₀ : Global.Diff)
    (h : g₀ (chart q x) ∈ north) :
    Center.Joint (fun g : Global.Diff => recover j ∘ g ∘ chart q) (g₀,x) := by
  have he : Center.Joint (fun _ : Global.Diff => embed ∘ chart q) (g₀,x) :=
    Center.Joint.const ((chart_smooth q).contDiffAt.of_le (by decide))
  have hc : ContinuousAt (fun z : Global.Diff × Model => chart q z.2) (g₀,x) :=
    ((chart_cont q).comp continuous_snd).continuousAt
  have hj := Center.evaluate (X := fun _ => chart q) he hc
  have hr : Center.Joint (fun _ : Global.Diff => recover j ∘ retract)
      (g₀,embed (g₀ (chart q x))) :=
    Center.Joint.const ((recover_smooth j h).of_le (by decide))
  simpa only [Function.comp_def,retract_embed] using Center.Joint.comp hj hr

#print axioms joint_chart
end Closing.Local.Escape

