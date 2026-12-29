module

public import ClosingVerification.BoxDecay

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Bounds on the first variation of each strong component of a
boundary solution. All choices are independent of the length. -/
noncomputable section
namespace Closing.Local.Split.BoxForm
open Filter Topology Angular Saddle Saddle.GraphGrowth Passage Finset Saddle.Centered
open scoped NNReal
set_option maxHeartbeats 1350000
variable {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Space X Y ℝ W → Space X Y ℝ W} {O : X ≃ₗᵢ[ℝ] X}
    {β A Λ σ C R : ℝ} {ε : ℝ≥0}
    {B : BoxForm G O β A Λ σ C ε}
    {n : ℕ} {F : Space X Y ℝ W → Saddle.Path n (X × Y) (ℝ × W)}

theorem curve_size (hf : ContDiff ℝ 2 F) (z : Space X Y ℝ W) (i : ℕ) :
    ‖jetAt (curve F i) z‖ ≤ pathSize (sAt F) (uAt F) z i := by
  let u := uAt F i
  let s := sAt F i
  have hs := df (smooth_curve hf i).fst z
  have hu := df (smooth_curve hf i).snd z
  have hx : DifferentiableAt ℝ s z := hs
  have hy : DifferentiableAt ℝ u z := hu
  have hdef : curve F i = fun x => (s x,u x) := rfl
  rw [jetAt,Prod.norm_def,hdef,hx.fderiv_prodMk hy]
  apply max_le
  · rw [Prod.norm_def]
    exact le_trans (max_le (le_add_of_nonneg_right (norm_nonneg (u z)))
      (le_add_of_nonneg_left (norm_nonneg (s z)))) (le_add_of_nonneg_right
        (add_nonneg (j1_nonneg _ _) (j1_nonneg _ _)))
  · apply le_trans _ (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (j1_nonneg _ _) (j1_nonneg _ _))
    intro v
    rw [ContinuousLinearMap.prod_apply,Prod.norm_def,add_mul]
    exact max_le (((fderiv ℝ s z).le_opNorm v).trans (le_add_of_nonneg_right
        (mul_nonneg (j1_nonneg _ _) (norm_nonneg _))))
      (((fderiv ℝ u z).le_opNorm v).trans (le_add_of_nonneg_left
        (mul_nonneg (j1_nonneg _ _) (norm_nonneg _))))

theorem jet_mass (hf : ContDiff ℝ 2 F) (z : Space X Y ℝ W)
    (hr : mass n (pathSize (sAt F) (uAt F) z) ≤ R) :
    mass n (fun i => ‖jetAt (curve F i) z‖) ≤ R := by
  refine le_trans ?_ hr
  exact sum_le_sum (fun j _ => curve_size hf z j)

theorem fast_tails (h : B.Solves F) (hf : ContDiff ℝ 2 F) (z : Space X Y ℝ W)
    (hr : mass n (pathSize (sAt F) (uAt F) z) ≤ R) (he : 2*ε*R ≤ Λ) (ht : σ*(2*ε*R) ≤ 1/2) :
    (∀ i ≤ n, ‖jetAt (low ∘ curve F i) z‖ ≤ (2*Λ)^i*R) ∧
    (∀ i ≤ n, ‖jetAt (high ∘ curve F i) z‖ ≤ (2*σ)^(n-i)*R) := by
  refine tails h hf z (fun i hi => ?_) he ht
  exact (point_mass (x := fun j => ‖jetAt (curve F j) z‖)
    (fun j _ => norm_nonneg _) hi).trans (jet_mass hf z hr)

#print axioms fast_tails
end Closing.Local.Split.BoxForm
