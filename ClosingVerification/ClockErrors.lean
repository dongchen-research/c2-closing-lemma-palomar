module

public import ClosingVerification.PassageSegment
public import ClosingVerification.PassageMixed

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Pass from the inverse bound on the fast block and the mixed weak
estimate to the two pointwise bounds used by the terminal gate. -/
noncomputable section
namespace Closing.Local.Split.Segment
open Filter Topology Angular Saddle Saddle.GraphGrowth Passage Finset
open scoped NNReal
set_option maxHeartbeats 1200000
variable {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} {β A R σ C : ℝ} {O : X ≃ₗᵢ[ℝ] X} {D : Y →L[ℝ] Y}
    {M : W ≃L[ℝ] W} {u : Space X Y ℝ W → Space X Y ℝ W}
    {ε : ℝ≥0} {x : ℕ → Space X Y ℝ W}
    (h : Segment x n O D M β A ε u)
include h

theorem back (hm : ‖M.symm.toContinuousLinearMap‖ ≤ σ/2)
    (he : σ*ε ≤ 1) (i : ℕ) (hi : i < n) :
    ‖(x i).2.2‖ ≤ σ * ‖(x (i+1)).2.2‖ := by
  have hs : 0 ≤ σ/2 := (norm_nonneg _).trans hm
  have hu := h.center.fast_global h.planes (x i)
  have hi' : (x i).2.2 = M.symm ((x (i+1)).2.2 - (u (x i)).2.2) := by
    rw [h.step i hi,Prod.snd_add,Prod.snd_add,add_sub_cancel_right,M.symm_apply_apply]
  have h₁ := M.symm.toContinuousLinearMap.le_of_opNorm_le hm ((x (i+1)).2.2 - (u (x i)).2.2)
  rw [ContinuousLinearEquiv.coe_coe,← hi'] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add le_rfl hu)) hs)
  linarith only [h₂,mul_le_mul_of_nonneg_right he (norm_nonneg (x i).2.2)]

theorem fast_decay (hm : ‖M.symm.toContinuousLinearMap‖ ≤ σ/2)
    (he : σ*ε ≤ 1) (hc : ‖(x n).2.2‖ ≤ C) (i : ℕ) (hi : i ≤ n) :
    ‖(x i).2.2‖ ≤ C * σ^(n-i) := by
  have hs : 0 ≤ σ := by linarith [norm_nonneg M.symm.toContinuousLinearMap]
  induction hi using Nat.decreasingInduction with
  | self => simpa using hc
  | of_succ i hi ih =>
    apply (h.back hm he i hi).trans
    apply (mul_le_mul_of_nonneg_left ih hs).trans
    rw [show n-i = n-(i+1)+1 by omega,pow_succ]
    exact le_of_eq (by ring)

theorem weak_error (hm : ‖M.symm.toContinuousLinearMap‖ ≤ σ/2)
    (he : σ*ε ≤ 1) (hc : ‖(x n).2.2‖ ≤ C)
    (hr : ‖(x 0).1‖ + ‖(x n).2‖ ≤ (1-(1/2+2*ε))*R)
    (he' : A⁻¹*ε*R ≤ 1/2) (i : ℕ) (hi : i < n) :
    |(x (i+1)).2.1 - (-A)*(x i).2.1| ≤
      (ε*(1 + stableFactor ε β R * C)) * (‖x i‖ * |(x i).2.1| + β^i*σ^(n-i)) := by
  have hs : 0 ≤ σ := by linarith [norm_nonneg M.symm.toContinuousLinearMap]
  have hb := h.hb
  have hc' := (norm_nonneg _).trans hc
  have hv := (h.sharp hr he').2 i hi.le
  have hu := h.center.weak_scalar h.planes (x i).1 (x i).2.1 (x i).2.2
  have hz := h.fast_decay hm he hc i hi.le
  have hR : 0 ≤ R := by
    have hg := h.gap
    exact nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ ‖(x 0).1‖ + ‖(x n).2‖).trans hr)
      (sub_pos.mpr hg)
  have hF : 0 ≤ stableFactor ε β R := by unfold stableFactor; positivity
  rw [h.step i hi,Prod.snd_add,Prod.fst_add,add_sub_cancel_left]
  refine hu.trans ?_
  have hq := mul_le_mul hv hz (norm_nonneg _) ((norm_nonneg _).trans hv)
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl hq) ε.coe_nonneg).trans
  change (ε:ℝ) * (‖x i‖ * |(x i).2.1| + _) ≤ _
  linarith only [show 0 ≤ (ε:ℝ)*(stableFactor ε β R * C)*‖x i‖*|(x i).2.1| by positivity,
    show 0 ≤ (ε:ℝ)*β^i*σ^(n-i) by positivity]

#print axioms fast_decay
#print axioms weak_error
end Closing.Local.Split.Segment
