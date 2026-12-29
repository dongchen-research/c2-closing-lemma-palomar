module

public import ClosingVerification.JetScale

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]
noncomputable section
open Filter Set Topology Function Metric
namespace Closing.StripDomain
open LinkRound
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y a : E} {f : E → F} {ε h R : ℝ}

theorem bound_on_ball (hR : 0 ≤ R) (hε : 0 ≤ ε) (h0 : f 0 = 0)
    (hf : ∀ z, ‖z‖ ≤ R → DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ ε)
    (hy : ‖y‖ ≤ R) : ‖f y‖ ≤ ε * R := by
  have hb : Convex ℝ (closedBall (0:E) R) := convex_closedBall _ _
  have hf' (z : E) (hz : z ∈ closedBall (0:E) R) :=
    hf z (by simpa [mem_closedBall] using hz)
  have hq := hb.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hf' z hz).1.hasFDerivAt.hasFDerivWithinAt) (fun z hz => (hf' z hz).2)
    (mem_closedBall_self hR) (show y ∈ closedBall (0:E) R by simpa [mem_closedBall] using hy)
  rw [h0,sub_zero,sub_zero] at hq
  exact hq.trans (mul_le_mul_of_nonneg_left hy hε)

theorem jet_blow (hR : 1 ≤ R) (hε : 0 ≤ ε) (hh : h ≠ 0)
    (hf : ∀ z, ‖z‖ ≤ R → ContDiffAt ℝ 2 f (a+h • z) ∧ ‖second f (a+h • z)‖ ≤ ε)
    (hy : ‖y‖ ≤ R) : NormJet (blow f a h) y (ε * R * R) := by
  have hr := zero_le_one.trans hR
  have hd (z : E) (hz : ‖z‖ ≤ R) := blow_smooth (hf z hz).1
  have h₂ (z : E) (hz : ‖z‖ ≤ R) : ‖second (blow f a h) z‖ ≤ ε := by
    rw [blow_second (hf z hz).1 hh]; exact (hf z hz).2
  have h₀ : fderiv ℝ (blow f a h) 0 = 0 := by
    rw [blow_first (hf 0 (by simpa using hr)).1]
    simp
  have h₁ (z : E) (hz : ‖z‖ ≤ R) : ‖fderiv ℝ (blow f a h) z‖ ≤ ε * R :=
    bound_on_ball hr hε h₀ (fun w hw =>
      ⟨((hd w hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num),h₂ w hw⟩) hz
  have hp := mul_nonneg hε hr
  exact ⟨hd y hy,bound_on_ball hr hp (by simp [blow]) (fun z hz =>
     ⟨(hd z hz).differentiableAt (by norm_num),h₁ z hz⟩) hy,
    (h₁ y hy).trans (le_mul_of_one_le_right hp hR),
    (h₂ y hy).trans ((le_mul_of_one_le_right hε hR).trans (le_mul_of_one_le_right hp hR))⟩

#print axioms jet_blow
end Closing.StripDomain
