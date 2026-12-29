module

public import ClosingVerification.Bridge

@[expose] public section
noncomputable section
namespace Closing.Angular.Sample
open Homogeneous

def inputs : Concrete.V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (w.1,w.2.1.ofLp,w.2.2.ofLp)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem smooth_quad (A : Polar) (e : OutputEquiv) :
    ContDiff ℝ 1 (inCoordinates A e) := by
  let D : System := ⟨A,fun _ _ _ => 0,fun _ _ _ => 0,fun _ => 0,fun _ => 0⟩
  have h : ContDiff ℝ 1 (fun s => D.polarCLM (inputs s) (inputs s)) :=
    (D.polarCLM.contDiff.comp inputs.contDiff).clm_apply inputs.contDiff
  exact e.toContinuousLinearMap.contDiff.comp
    ((contDiff_const (c := (2:ℝ)⁻¹)).smul h)

theorem scale_quad (A : Polar) (e : OutputEquiv) (r : ℝ) (w : Concrete.V) :
    inCoordinates A e (r • w) = r^2 • inCoordinates A e w := by
  change e ((2:ℝ)⁻¹ • A (inputs (r • w)) (inputs (r • w))) =
    r^2 • e ((2:ℝ)⁻¹ • A (inputs w) (inputs w))
  simp only [map_smul, LinearMap.smul_apply, smul_smul, sq]
  congr 1
  ring

#print axioms smooth_quad
#print axioms scale_quad
end Closing.Angular.Sample
