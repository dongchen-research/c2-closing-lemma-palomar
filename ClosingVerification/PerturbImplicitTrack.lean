module

public import ClosingVerification.PerturbImplicitScaled

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Patching local inverse branches with a continuous approximate
center. The guide need not solve the reference equation. -/
noncomputable section
namespace Closing.PerturbImplicit
open Filter Topology Metric LinkRound
open scoped NNReal
set_option maxHeartbeats 1100000
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P Q : F → F} {c : F} {L : E →L[ℝ] F} {x : E} {g : E → F}
    {r N M ε : ℝ}

theorem Tube.moved (h : Tube P Q c (L x) r N M ε) (hg : ContinuousAt g x)
    (hc : dist c (g x) ≤ r/8) :
    branch P g L r =ᶠ[𝓝 x] branch P (fun _ => c) L r := by
  let u := branch P (fun _ => c) L r
  obtain ⟨hu,hp⟩ := h.smooth_branch (g := fun _ => c) continuousAt_const
  have ht : dist (u x) c < r/4 := mem_ball.mp h.interior
  have hd : ∀ᶠ y in 𝓝 x, dist (u y) (g y) < r/2 :=
    (hu.continuousAt.dist hg).eventually (gt_mem_nhds
      ((dist_triangle _ c _).trans_lt (by linarith [h.radius])))
  have hv : ∀ᶠ y in 𝓝 x, dist c (g y) < r/2 :=
    (continuousAt_const.dist hg).eventually (gt_mem_nhds (by linarith [h.radius]))
  filter_upwards [hp,hd,hv] with y hy hdy hvy
  have he : ∃ w, dist w (g y) ≤ r/2 ∧ P w = L y := ⟨u y,hdy.le,hy⟩
  rw [branch,pick,dite_eq_left he]
  have mem (v : F) (hh : dist v (g y) ≤ r/2) : v ∈ closedBall c r := by
    rw [dist_comm] at hvy
    exact mem_closedBall.mpr ((dist_triangle _ (g y) _).trans (by linarith))
  obtain ⟨D,hD⟩ := bijective h.regular
  have hq := (h.contraction hD).dist_le_mul _ (mem _ he.choose_spec.1) _ (mem _ hdy.le)
  change P (u y) = L y at hy
  rw [he.choose_spec.2,hy] at hq
  have hz (a b d : F) (h : dist (a-d) (b-d) ≤ ((1/2:ℝ≥0):ℝ)*dist a b) : a = b := by
    rw [dist_sub_right] at h
    norm_num at h
    exact dist_le_zero.mp (by linarith)
  exact hz _ _ _ hq

theorem Tube.reference_tube (h : Tube P Q c (L x) r N M ε) :
    Tube Q Q c (L x) r N M 0 := by
  have hp := h.scale_pos
  have he := h.nonneg
  refine ⟨h.radius,h.scale,h.bound,le_rfl,?_,by simpa using h.radius,
    h.base,h.regular,h.reference,h.reference,h.constant,h.size,by simp,
    fun _ _ => by simp,fun _ _ => by simp⟩
  linarith only [h.small,show 0 ≤ N*ε by positivity]

theorem Tube.guide (h : Tube P Q c (L x) r N M ε) (hg : ContinuousAt g x)
    (hc : dist c (g x) ≤ r/8) :
    branch Q g L r x = c ∧ ContDiffAt ℝ 2 (branch Q g L r) x ∧
      Q ∘ branch Q g L r =ᶠ[𝓝 x] L := by
  have h₀ := h.reference_tube
  have hu := h₀.moved hg hc
  obtain ⟨hs,he⟩ := h₀.smooth_branch (g := fun _ => c) continuousAt_const
  refine ⟨?_,hs.congr_of_eventuallyEq hu,?_⟩
  · rw [hu.self_of_nhds]
    exact (h₀.solution.2.2 _ (mem_closedBall_self h.radius.le) h.base).symm
  · filter_upwards [hu,he] with y hy hy'
    rw [Function.comp_apply,hy]
    exact hy'

def solve (P Q : F → F) (g : E → F) (L : E →L[ℝ] F) (r : ℝ) :=
  branch P (branch Q g L r) L r

theorem Tube.solved (h : Tube P Q c (L x) r N M ε) (hg : ContinuousAt g x)
    (hc : dist c (g x) ≤ r/8) (hL : ‖L‖ ≤ 1) :
    P (solve P Q g L r x) = L x ∧ Loss (solve P Q g L r) (branch Q g L r) x N M ε ∧
      ∀ w ∈ closedBall c r, P w = L x → w = solve P Q g L r x := by
  obtain ⟨h₀,hu,he⟩ := h.guide hg hc
  have h' : Tube P Q (branch Q g L r x) (L x) r N M ε := by rw [h₀]; exact h
  refine ⟨h'.solution.1,h'.implicit_loss hu he hL,?_⟩
  intro w hw hw'
  exact h'.solution.2.2 _ (by rw [h₀]; exact hw) hw'

#print axioms Tube.solved
end Closing.PerturbImplicit

