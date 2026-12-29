module

public import ClosingVerification.BoxForm

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! First variations in the two coordinates with the strong rates. -/
noncomputable section
namespace Closing.Saddle.Centered
open Passage ContinuousLinearMap
open scoped NNReal
set_option maxHeartbeats 1300000
variable {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {x : E → V} {z : E}

theorem jetAt_linear (p : V →L[ℝ] W) (hx : DifferentiableAt ℝ x z) :
    ‖jetAt (p ∘ x) z‖ ≤ ‖p‖*‖jetAt x z‖ := by
  rw [jetAt,Prod.norm_def,fderiv_comp z p.differentiableAt hx,p.fderiv]
  exact max_le ((p.le_opNorm _).trans (mul_le_mul_of_nonneg_left (jetAt_size x z)
    (norm_nonneg _))) ((p.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      (show ‖fderiv ℝ x z‖ ≤ ‖jetAt x z‖ by rw [jetAt,Prod.norm_def]; exact le_max_right _ _)
        (norm_nonneg _)))

theorem jetAt_add (hx : DifferentiableAt ℝ x z) {y : E → V}
    (hy : DifferentiableAt ℝ y z) :
    ‖jetAt (x+y) z‖ ≤ ‖jetAt x z‖ + ‖jetAt y z‖ := by
  have he : jetAt (x+y) z = jetAt x z + jetAt y z :=
    Prod.ext rfl (hx.hasFDerivAt.add hy.hasFDerivAt).fderiv
  rw [he]
  exact norm_add_le _ _

theorem jetAt_sub (hx : DifferentiableAt ℝ x z) {y : E → V}
    (hy : DifferentiableAt ℝ y z) :
    ‖jetAt (x-y) z‖ ≤ ‖jetAt x z‖ + ‖jetAt y z‖ := by
  have he : jetAt (x-y) z = jetAt x z - jetAt y z :=
    Prod.ext rfl (hx.hasFDerivAt.sub hy.hasFDerivAt).fderiv
  rw [he]
  exact norm_sub_le _ _

theorem jetAt_plane (p : V →L[ℝ] W) {u : V → W} {ε : ℝ≥0}
    (hc : Centered u ε)
    (hv : ∀ a, ‖u a‖ ≤ ε*‖a‖*‖p a‖)
    (hd : ∀ a b, ‖fderiv ℝ u a b‖ ≤ ε*‖p a‖*‖b‖ + ε*‖a‖*‖p b‖)
    (hx : DifferentiableAt ℝ x z) :
    ‖jetAt (u ∘ x) z‖ ≤ 2*ε*‖jetAt x z‖*‖jetAt (p ∘ x) z‖ := by
  rw [jetAt,Prod.norm_def,fderiv_comp z (df hc.smooth _) hx]
  apply max_le
  · refine (hv (x z)).trans (mul_le_mul ?_ (jetAt_size (p ∘ x) z) (norm_nonneg _) (by positivity))
    exact mul_le_mul (by linarith [ε.coe_nonneg]) (jetAt_size x z) (norm_nonneg _) (by positivity)
  · apply opNorm_le_bound _ (by positivity)
    intro v
    refine (hd (x z) (fderiv ℝ x z v)).trans ?_
    have hp : ‖p (fderiv ℝ x z v)‖ ≤ ‖jetAt (p ∘ x) z‖ * ‖v‖ := by
      have hh := jetAt_op (p ∘ x) z v
      rw [fderiv_comp z p.differentiableAt hx,p.fderiv] at hh
      exact hh
    refine (add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left (jetAt_size (p ∘ x) z) ε.coe_nonneg)
        (jetAt_op x z v) (norm_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left (jetAt_size x z) ε.coe_nonneg)
        hp (norm_nonneg _) (by positivity))).trans ?_
    apply le_of_eq
    ring

theorem jetAt_bound (p : V →L[ℝ] W) (hp : ∀ a, ‖p a‖ ≤ ‖a‖)
    (hx : DifferentiableAt ℝ x z) : ‖jetAt (p ∘ x) z‖ ≤ ‖jetAt x z‖ :=
  (jetAt_linear p hx).trans (mul_le_of_le_one_left (norm_nonneg _)
    (opNorm_le_bound _ zero_le_one fun a => by simpa using hp a))

#print axioms jetAt_plane
end Closing.Saddle.Centered
