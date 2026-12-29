module

public import ClosingVerification.LocalSphere
public import ClosingVerification.CenterJoint

@[expose] public section
/-! Smooth local coordinates on the product of spheres. -/
noncomputable section
open Filter Set Function Topology
open scoped ContDiff
namespace Closing.Charts
open Global

abbrev X := E 3 × E 25

structure Chart extends OpenPartialHomeomorph M X where
  fwd : ∀ x ∈ toOpenPartialHomeomorph.source,
    ContDiffAt ℝ ∞ (toOpenPartialHomeomorph ∘ Local.retract) (embed x)
  bwd : ∀ z ∈ toOpenPartialHomeomorph.target,
    ContDiffAt ℝ ∞ (embed ∘ toOpenPartialHomeomorph.symm) z

instance : CoeFun Chart (fun _ => M → X) := ⟨fun c => c.toOpenPartialHomeomorph⟩

end Closing.Charts
