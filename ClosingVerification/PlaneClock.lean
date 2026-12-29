module

public import ClosingVerification.ConformalPlane
public import ClosingVerification.LocalSplits

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Conformal coordinates measured in the Euclidean clock norm.
The iterates agree with the phase in the angular test, including
the sign of the scalar clock. -/
noncomputable section
namespace Closing.Local.Split
open Filter Topology Angular Escape Saddle
open Real
set_option maxHeartbeats 1400000

def pairZ : Concrete.Z ≃L[ℝ] Saddle.Clock.V := LinearEquiv.toContinuousLinearEquiv ({
  toFun z := (z 0,z 1)
  invFun w := zRead ![w.1,w.2]
  left_inv z := by ext i; fin_cases i <;> rfl
  right_inv w := rfl
  map_add' z w := rfl
  map_smul' c w := rfl
} : Concrete.Z ≃ₗ[ℝ] Saddle.Clock.V)

def movement (t : ℝ) (x : Concrete.Z) :=
  pairZ.symm (Saddle.Clock.spin t (pairZ x))

theorem cancel (t : ℝ) (x : Concrete.Z) : movement (-t) (movement t x) = x := by
  unfold movement
  rw [pairZ.apply_symm_apply,ContinuousLinearEquiv.symm_apply_eq]
  generalize pairZ x = w
  have hh := sin_sq_add_cos_sq (2*π*t)
  apply Prod.ext <;> simp only [Saddle.Clock.spin,mul_neg,cos_neg,sin_neg]
  · linear_combination w.1 * hh
  · linear_combination w.2 * hh

def rotation (t : ℝ) : Concrete.Z ≃ₗᵢ[ℝ] Concrete.Z where
  toFun := movement t
  invFun := movement (-t)
  left_inv := cancel t
  right_inv x := by simpa only [neg_neg] using cancel (-t) x
  map_add' x y := by
    unfold movement
    rw [map_add pairZ,← map_add pairZ.symm]
    apply congrArg pairZ.symm
    apply Prod.ext <;> simp [Saddle.Clock.spin] <;> ring
  map_smul' c x := by
    unfold movement
    change pairZ.symm (Saddle.Clock.spin t (pairZ (c • x))) = c • _
    rw [map_smul pairZ,← map_smul pairZ.symm]
    apply congrArg pairZ.symm
    apply Prod.ext <;> simp [Saddle.Clock.spin] <;> ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,
      Fin.sum_univ_two]
    change (cos (2*π*t)*x 0 - sin (2*π*t)*x 1)^2 +
      (sin (2*π*t)*x 0 + cos (2*π*t)*x 1)^2 = x 0^2 + x 1^2
    linear_combination (x 0^2+x 1^2) * sin_sq_add_cos_sq (2*π*t)

theorem angular_step (t : ℝ) (a : Rotation.Direction) :
    zRead (System.angles (a+t)).val = rotation t (zRead (System.angles a).val) := by
  have h : (AddCircle.toCircle (t : Rotation.Direction) : ℂ) =
      (cos (2*π*t) : ℂ) + sin (2*π*t)*Complex.I := by
    rw [AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,Complex.exp_mul_I,
      ← Complex.ofReal_sin,← Complex.ofReal_cos]
  apply pairZ.injective
  change pairZ _ = pairZ (pairZ.symm _)
  rw [pairZ.apply_symm_apply]
  change ((System.angles (a+t)).val 0,(System.angles (a+t)).val 1) =
    Saddle.Clock.spin t ((System.angles a).val 0,(System.angles a).val 1)
  apply Prod.ext <;> simp [Saddle.Clock.spin,System.angles,System.coordinates,
    AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add,h,-Complex.ofReal_cos,-Complex.ofReal_sin,Complex.mul_re,Complex.mul_im] <;> ring

theorem angular_power (t : ℝ) (n : ℕ) :
    zRead (System.angles (n • (t : Rotation.Direction))).val = (rotation t)^[n] (zRead e) := by
  induction n with
  | zero => rw [zero_smul,Function.iterate_zero_apply]; simpa using congrArg zRead (angle_power 0)
  | succ n ih => rw [add_smul,one_smul,angular_step,ih,Function.iterate_succ_apply']

#print axioms rotation
#print axioms angular_power
end Closing.Local.Split
