module

public import ClosingVerification.NormJet

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]
/-! Dilation of a twice differentiable map after subtracting its
affine jet. The proof only uses second derivatives on the original
box, with no modulus of continuity required after dilation. -/
noncomputable section
open Filter Set Topology Function Metric
namespace Closing.StripDomain
open LinkRound
set_option maxHeartbeats 850000
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y a : E} {f : E → F} {ε h R : ℝ}

def blow (f : E → F) (a : E) (h : ℝ) (y : E) :=
  (h^2)⁻¹ • (f (a+h • y) - (f a + h • (fderiv ℝ f a y)))

def dil (a : E) (h : ℝ) (y : E) := a+h • y

theorem dil_smooth (a : E) (h : ℝ) : ContDiff ℝ 2 (dil a h) := by unfold dil; fun_prop

theorem deriv_dil (a : E) (h : ℝ) :
    fderiv ℝ (dil a h) = fun _ => h • ContinuousLinearMap.id ℝ E :=
  funext fun x => (((hasFDerivAt_id (𝕜 := ℝ) x).const_smul h).const_add a).fderiv

theorem blow_smooth (hf : ContDiffAt ℝ 2 f (a+h • y)) :
    ContDiffAt ℝ 2 (blow f a h) y :=
  (hf.comp y (dil_smooth a h).contDiffAt |>.sub
    (contDiffAt_const.add (contDiffAt_const.smul (fderiv ℝ f a).contDiff.contDiffAt))) |>.const_smul _

theorem blow_first (hf : ContDiffAt ℝ 2 f (a+h • y)) :
    fderiv ℝ (blow f a h) y =
      (h^2)⁻¹ • (h • (fderiv ℝ f (a+h • y) - fderiv ℝ f a)) := by
  have hd := (hf.differentiableAt (by norm_num)).hasFDerivAt.comp y
    (((hasFDerivAt_id (𝕜 := ℝ) y).const_smul h).const_add a)
  have hh := ((hd.sub (((fderiv ℝ f a).hasFDerivAt.const_smul h).const_add (f a))).const_smul
    (h^2)⁻¹).fderiv
  refine hh.trans ?_
  congr 1
  ext1 v
  simp [smul_sub]

theorem blow_second (hf : ContDiffAt ℝ 2 f (a+h • y)) (hh : h ≠ 0) :
    second (blow f a h) y = second f (a+h • y) := by
  have heq : fderiv ℝ (blow f a h) =ᶠ[𝓝 y] fun z =>
      (h^2)⁻¹ • (h • (fderiv ℝ f (a+h • z) - fderiv ℝ f a)) := by
    filter_upwards [(dil_smooth a h).continuous.continuousAt.eventually
      (hf.eventually (by simp))] with z hz
    exact blow_first hz
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp y (((hasFDerivAt_id (𝕜 := ℝ) y).const_smul h).const_add a)
  rw [second,heq.fderiv_eq]
  refine (((hd.sub_const (fderiv ℝ f a)).const_smul h).const_smul (h^2)⁻¹).fderiv.trans ?_
  ext1 v
  change (h^2)⁻¹ • h • second f (a+h • y) (h • v) = second f (a+h • y) v
  rw [map_smul,smul_smul,smul_smul,show (h^2)⁻¹ * h * h = 1 by field_simp,one_smul]

#print axioms blow_second
end Closing.StripDomain
