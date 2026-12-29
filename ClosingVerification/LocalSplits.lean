module

public import ClosingVerification.EuclideanClock
public import ClosingVerification.TranslatedSaddle
public import ClosingVerification.SpectralChart

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The nominal four blocks in the two orientations, using the
Euclidean norm on the reversed plane clock only. -/
noncomputable section
namespace Closing.Local.Split
open Angular Escape TranslatedSaddle Saddle.GraphGrowth
set_option maxHeartbeats 1400000

abbrev VP := Saddle.Space ℝ Y ℝ (Clock × Y)
abbrev VQ := Saddle.Space Concrete.Z Y ℝ (ℝ × Y)

def atP : Model ≃L[ℝ] VP := LinearEquiv.toContinuousLinearEquiv ({
  toFun x := ((x.1.1,x.2),x.1.2.2.1,x.1.2.1,x.1.2.2.2)
  invFun x := ((x.1.1,x.2.2.1,x.2.1,x.2.2.2),x.1.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
} : Model ≃ₗ[ℝ] VP)

def atQ : Model ≃L[ℝ] VQ := LinearEquiv.toContinuousLinearEquiv ({
  toFun x := ((zRead x.1.2.1,x.1.2.2.2),x.1.2.2.1,x.1.1,x.2)
  invFun x := ((x.2.2.1,x.1.1.ofLp,x.2.1,x.1.2),x.2.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
} : Model ≃ₗ[ℝ] VQ)

def reflection (n : ℕ) : (Fin (n+1) → ℝ) ≃ₗᵢ[ℝ] (Fin (n+1) → ℝ) where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip
  map_add' x y := by
    funext i
    cases i using Fin.cases with
    | zero => simp [flip,add_comm]
    | succ i => simp [flip,tail]
  map_smul' a x := flip_smul a x
  norm_map' x := by
    have h (w : Fin (n+1) → ℝ) : ‖flip w‖ ≤ ‖w‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      cases i using Fin.cases with
      | zero => simpa [flip] using norm_le_pi_norm w 0
      | succ i => simpa [flip] using (show ‖tail w i‖ ≤ ‖w‖ from norm_le_pi_norm w i.succ)
    exact le_antisymm (h _) (by simpa using h (flip x))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def multiple {a : ℝ} (h : a ≠ 0) (O : E ≃ₗᵢ[ℝ] E) : E ≃L[ℝ] E where
  toFun x := a • O x
  invFun x := O.symm (a⁻¹ • x)
  left_inv x := by
    change O.symm (a⁻¹ • a • O x) = x
    rw [inv_smul_smul₀ h,O.symm_apply_apply]
  right_inv x := by
    change a • O (O.symm (a⁻¹ • x)) = x
    rw [O.apply_symm_apply,smul_inv_smul₀ h]
  map_add' x y := by rw [map_add,smul_add]
  map_smul' c x := by simp [smul_comm a c]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem norm_multiple {a : ℝ} (h : a ≠ 0) (O : E ≃ₗᵢ[ℝ] E) :
    ‖(multiple h O).toContinuousLinearMap‖ ≤ |a| ∧
    ‖(multiple h O).symm.toContinuousLinearMap‖ ≤ |a|⁻¹ := by
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) ?_
    intro x
    change ‖a • O x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,O.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro x
    change ‖O.symm (a⁻¹ • x)‖ ≤ _
    rw [O.symm.norm_map,norm_smul,Real.norm_eq_abs,abs_inv]

variable (r : Rates)
def weakP := multiple (neg_ne_zero.mpr r.hb.ne') (LinearIsometryEquiv.refl ℝ ℝ)
def weakQ := multiple (neg_ne_zero.mpr r.hb.ne') EuclideanClock.turn
def stableP := multiple r.hl.ne' (reflection 11)
def stableQ := multiple r.hl.ne' (LinearIsometryEquiv.refl ℝ Y)
def scalar := multiple (neg_ne_zero.mpr r.ha.ne') (LinearIsometryEquiv.refl ℝ ℝ)
def fastP := (multiple (inv_ne_zero r.hσ.ne') (reflection 1)).prodCongr
  (multiple (inv_ne_zero r.hl.ne') (LinearIsometryEquiv.refl ℝ Y))
def fastQ := (multiple (inv_ne_zero r.hσ.ne') (LinearIsometryEquiv.refl ℝ ℝ)).prodCongr
  (multiple (inv_ne_zero r.hl.ne') (reflection 11))
def diagP := ((weakP r).prodCongr (stableP r)).prodCongr ((scalar r).prodCongr (fastP r))
def diagQ := ((weakQ r).prodCongr (stableQ r)).prodCongr ((scalar r).prodCongr (fastQ r))

theorem stepP (x : Model) : atP (r.P x) = diagP r (atP x) := rfl
theorem stepQ (x : Model) : atQ (r.invQ x) = diagQ r (atQ x) := by
  change ((zRead (rotInv (r.b • x.1.2.1)),r.lam • x.1.2.2.2),
    -r.a*x.1.2.2.1,x.1.1/r.σ,flip (r.lam⁻¹ • x.2)) =
    (((-r.b) • EuclideanClock.turn (zRead x.1.2.1),r.lam • x.1.2.2.2),
    -r.a*x.1.2.2.1,r.σ⁻¹*x.1.1,r.lam⁻¹ • flip x.2)
  rw [EuclideanClock.reverse_step,flip_smul,div_eq_mul_inv,mul_comm x.1.1]

#print axioms stepP
#print axioms stepQ
#print axioms norm_multiple
end Closing.Local.Split
