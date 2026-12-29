module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
open scoped NNReal

/-! A globally smooth inverse for identity minus a contraction.
We apply Banach to get the unique inverse at each right-hand side and
the inverse function theorem to prove C² dependence on that side. -/
noncomputable section
namespace Closing.Saddle
open Filter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem inverse_contraction {K : ℝ≥0} (F : E → E) (hF : ContDiff ℝ 2 F)
    (h : ContractingWith K F) :
    ∃ G : E → E, ContDiff ℝ 2 G ∧
      (∀ b x, G b = x ↔ x = F x + b) ∧
      ∀ b c, (1-(K:ℝ)) * dist (G b) (G c) ≤ dist b c := by
  let T := fun b x => F x + b
  have hT (b : E) : ContractingWith K (T b) := by
    refine ⟨h.1,lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_⟩
    unfold T
    rw [dist_add_right]
    exact h.2.dist_le_mul x y
  let G := fun b => ContractingWith.fixedPoint (T b) (hT b)
  have hg (b : E) : G b = F (G b) + b := (hT b).fixedPoint_isFixedPt.symm
  have hinv (b x : E) : G b = x ↔ x = F x + b :=
    ⟨fun he => he ▸ hg b, fun he => ((hT b).fixedPoint_unique he.symm).symm⟩
  have hleft (x : E) : G (((id : E → E) - F) x) = x :=
    (hinv _ _).mpr (add_sub_cancel (F x) x).symm
  refine ⟨G, ?_,hinv,?_⟩
  · have hs : ContDiff ℝ 2 ((id : E → E) - F) := contDiff_id.sub hF
    have hl (x : E) : ContDiffAt ℝ 2 G (((id : E → E) - F) x) := by
      have hn : ‖fderiv ℝ F x‖ < 1 :=
        (norm_fderiv_le_of_lipschitz ℝ h.2).trans_lt (show (K:ℝ) < 1 from h.1)
      obtain ⟨u,hu⟩ := IsUnit.one_sub_of_norm_lt_one hn
      let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit u
      have hd : HasFDerivAt ((id : E → E) - F) (e : E →L[ℝ] E) x := by
        change HasFDerivAt _ (u : E →L[ℝ] E) _
        rw [hu]
        exact (hasFDerivAt_id _).sub ((hF.differentiable (by norm_num) x).hasFDerivAt)
      have hc := hs.contDiffAt (x := x)
      have he := (hc.hasStrictFDerivAt hd (by norm_num)).localInverse_unique
        (g := G) (Eventually.of_forall hleft)
      exact (hc.to_localInverse hd (by norm_num)).congr_of_eventuallyEq he
    refine contDiff_iff_contDiffAt.mpr fun b => ?_
    have he : ((id : E → E) - F) (G b) = b := by
      change G b - F (G b) = b
      exact sub_eq_iff_eq_add'.mpr (hg b)
    exact he ▸ hl (G b)
  · intro b c
    have ht := dist_triangle (F (G b) + b) (F (G c) + b) (F (G c) + c)
    rw [dist_add_right,dist_add_left,← hg b,← hg c] at ht
    linarith [h.2.dist_le_mul (G b) (G c)]

#print axioms inverse_contraction
end Closing.Saddle

