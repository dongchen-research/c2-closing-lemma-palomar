module

public import ClosingVerification.PassageRatesFixed

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Apply the sharp rates to a finite orbit with no boundary derivatives.
The length and the trajectory are chosen after all the constants. -/
noncomputable section
namespace Closing.Local.Split
open Filter Topology Angular Saddle Saddle.GraphGrowth Passage Finset
open scoped NNReal
set_option maxHeartbeats 1650000
variable {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} {β A R : ℝ} {O : X ≃ₗᵢ[ℝ] X} {D : Y →L[ℝ] Y}
    {M : W ≃L[ℝ] W} {u : Space X Y ℝ W → Space X Y ℝ W}
    {ε : ℝ≥0} {x : ℕ → Space X Y ℝ W}

structure Segment (x : ℕ → Space X Y ℝ W) (n : ℕ) (O : X ≃ₗᵢ[ℝ] X) (D : Y →L[ℝ] Y)
    (M : W ≃L[ℝ] W) (β A : ℝ) (ε : ℝ≥0) (u : Space X Y ℝ W → Space X Y ℝ W) : Prop where
  center : Centered u ε
  planes : FlatPlanes u
  ha : 0 < A
  hb : 0 < β
  hd : ‖D‖ ≤ β
  hm : ‖M.symm.toContinuousLinearMap‖ ≤ A⁻¹
  aq : A⁻¹ ≤ 1/2
  bq : β ≤ 1/2
  gap : (1:ℝ)/2 + 2*ε < 1
  step : ∀ i < n, x (i+1) =
    (((-β) • O (x i).1.1,D (x i).1.2),(-A)*(x i).2.1,M (x i).2.2) + u (x i)

namespace Segment
variable (h : Segment x n O D M β A ε u)
include h
theorem sharp (hr : ‖(x 0).1‖ + ‖(x n).2‖ ≤ (1-(1/2+2*ε))*R)
    (he : A⁻¹*ε*R ≤ 1/2) :
    (∑ i ∈ range n, ‖x i‖) ≤ R ∧
    ∀ i ≤ n, ‖(x i).1‖ ≤ stableFactor ε β R * β^i := by
  let S := fun i (_ : ℝ) => (x i).1
  let U := fun i (_ : ℝ) => (x i).2
  have H := of_flat O D M h.center h.planes h.ha h.hb h.hd h.hm h.aq h.bq h.gap
  have F : Passage.Family (contracting O D β) (expanding M h.ha).symm.toContinuousLinearMap
      (fun y => (u y).1) (fun y => (u y).2) n S U := by
    refine ⟨fun _ _ => contDiff_const,fun _ _ => contDiff_const,?_⟩
    intro i hi
    constructor
    · funext t
      change (x (i+1)).1 = _
      rw [h.step i hi]
      rfl
    · funext t
      change (x i).2 = (expanding M h.ha).symm ((x (i+1)).2 - (u (x i)).2)
      rw [h.step i hi,Prod.snd_add,add_sub_cancel_right]
      exact ((expanding M h.ha).symm_apply_apply (x i).2).symm

  have hr' : dataSize n S U 0 ≤ (1-(1/2+2*ε))*R := by
    simpa [dataSize,S,U,j1] using hr
  have ht := mass_bound H F (0:ℝ) hr'
  constructor
  · apply le_trans _ ht
    rw [mass,sum_range_succ]
    apply le_add_of_le_of_nonneg _ (by unfold pathSize; exact add_nonneg (by positivity) (add_nonneg (j1_nonneg _ _) (j1_nonneg _ _)))
    apply sum_le_sum
    intro i _
    unfold pathSize
    refine le_add_of_le_of_nonneg ?_ (add_nonneg (j1_nonneg _ _) (j1_nonneg _ _))
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  · intro i hi
    exact (le_add_of_nonneg_right (j1_nonneg _ _)).trans (decay H F 0 hr' he i hi).1

theorem error (hr : ‖(x 0).1‖ + ‖(x n).2‖ ≤ (1-(1/2+2*ε))*R)
    (he : A⁻¹*ε*R ≤ 1/2) (i : ℕ) (hi : i < n) :
    ‖(x (i+1)).1.1 - (-β) • O (x i).1.1‖ ≤
      (ε*stableFactor ε β R)*β^i*‖x i‖ := by
  have hp := (h.center.halves h.planes.s h.planes.u).2.2.1
  have hv := hp.value ε.coe_nonneg (x i).1 (x i).2
  have hs := (h.sharp hr he).2 i hi.le
  rw [h.step i hi,Prod.fst_add,Prod.fst_add,add_sub_cancel_left]
  apply (norm_fst_le (u (x i)).1).trans
  refine hv.trans ?_
  calc (ε:ℝ) * ‖x i‖ * ‖(x i).1‖ ≤ ε * ‖x i‖ * (stableFactor ε β R * β^i) :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg ε.coe_nonneg (norm_nonneg _))
       _ = _ := by ring

#print axioms sharp
#print axioms error
end Segment
end Closing.Local.Split
