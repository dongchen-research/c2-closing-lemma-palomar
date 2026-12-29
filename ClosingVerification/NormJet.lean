module

public import ClosingVerification.LinkResidual
public import ClosingVerification.PerturbImplicitOutput

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]
/-! Two derivatives on the finite dimensional boxes. Each estimate is
pointwise, so one may restrict to common compact sets before composing. -/
noncomputable section
open Filter Set Topology Function Metric
namespace Closing.StripDomain
open LinkRound
set_option maxHeartbeats 850000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {f g : E → F} {ε η R : ℝ}

structure NormJet (f : E → F) (x : E) (ε : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  value : ‖f x‖ ≤ ε
  first : ‖fderiv ℝ f x‖ ≤ ε
  second : ‖LinkRound.second f x‖ ≤ ε

namespace NormJet
set_option backward.isDefEq.respectTransparency false
theorem nonneg (h : NormJet f x ε) : 0 ≤ ε := (norm_nonneg _).trans h.value

theorem mono (h : NormJet f x ε) (hε : ε ≤ η) : NormJet f x η :=
  ⟨h.smooth,h.value.trans hε,h.first.trans hε,h.second.trans hε⟩

theorem sub (h : NormJet f x ε) (k : NormJet g x η) : NormJet (f-g) x (ε+η) := by
  refine ⟨h.smooth.sub k.smooth,(norm_sub_le _ _).trans (add_le_add h.value k.value),?_,?_⟩
  · rw [fderiv_sub (h.smooth.differentiableAt (by norm_num)) (k.smooth.differentiableAt (by norm_num))]
    exact (norm_sub_le _ _).trans (add_le_add h.first k.first)
  · rw [second_sub h.smooth k.smooth]
    exact (norm_sub_le (LinkRound.second f x) (LinkRound.second g x)).trans (add_le_add h.second k.second)

theorem add (h : NormJet f x ε) (k : NormJet g x η) : NormJet (f+g) x (ε+η) := by
  have ha : fderiv ℝ (f+g) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [h.smooth.eventually (by simp),k.smooth.eventually (by simp)] with z hz hw
    exact fderiv_add (hz.differentiableAt (by norm_num)) (hw.differentiableAt (by norm_num))
  refine ⟨h.smooth.add k.smooth,(norm_add_le _ _).trans (add_le_add h.value k.value),?_,?_⟩
  · rw [ha.self_of_nhds]
    exact (norm_add_le _ _).trans (add_le_add h.first k.first)
  · rw [LinkRound.second,ha.fderiv_eq,fderiv_add
      ((h.smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      ((k.smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
    exact (norm_add_le (LinkRound.second f x) (LinkRound.second g x)).trans (add_le_add h.second k.second)

theorem pair {u : E → G} (h : NormJet f x ε) (k : NormJet u x ε) :
    NormJet (fun z => (f z,u z)) x ε := by
  refine ⟨h.smooth.prodMk k.smooth,?_,?_,second_pair_le h.smooth k.smooth h.second k.second⟩
  · rw [Prod.norm_def]; exact max_le h.value k.value
  · rw [(h.smooth.differentiableAt (by norm_num)).fderiv_prodMk
      (k.smooth.differentiableAt (by norm_num))]
    apply ContinuousLinearMap.opNorm_le_bound _ h.nonneg
    intro v
    rw [ContinuousLinearMap.prod_apply,Prod.norm_def]
    exact max_le ((fderiv ℝ f x).le_of_opNorm_le h.first v)
      ((fderiv ℝ u x).le_of_opNorm_le k.first v)

theorem normZero₂ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : ‖(0:E →L[ℝ] E →L[ℝ] F)‖ = 0 :=
  @norm_zero (E →L[ℝ] E →L[ℝ] F) _

theorem zero (x : E) (hε : 0 ≤ ε) : NormJet (fun _ => (0:F)) x ε := by
  refine ⟨contDiffAt_const,by simpa using hε,?_,?_⟩
  · simpa using hε
  · have he : fderiv ℝ (fun _ : E => (0:F)) = fun _ => 0 :=
      by ext1 y; simp
    rw [LinkRound.second,he,show fderiv ℝ (fun _ : E => (0:E →L[ℝ] F)) x = 0 by simp]
    exact (normZero₂ E F).le.trans hε

theorem post (h : NormJet f x ε) (L : F →L[ℝ] G) : NormJet (L ∘ f) x (‖L‖*ε) := by
  have hd := h.smooth.differentiableAt (by norm_num)
  refine ⟨L.contDiff.contDiffAt.comp x h.smooth,
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h.value (norm_nonneg _)),?_,?_⟩
  · rw [L.fderiv_comp_left hd]
    exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left h.first (norm_nonneg _))
  · refine (norm_second_comp L.contDiff.contDiffAt h.smooth).trans ?_
    rw [second_linear,L.fderiv,normZero₂ F G,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left h.second (norm_nonneg L)

theorem scale (h : NormJet f x ε) (r : ℝ) : NormJet (fun z => r • f z) x (|r| *ε) := by
  let L := r • ContinuousLinearMap.id ℝ F
  have hl : ‖L‖ ≤ |r| := by
    apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
    intro y
    exact le_of_eq (by change ‖r • y‖ = _; rw [norm_smul,Real.norm_eq_abs])
  exact (h.post L).mono (mul_le_mul_of_nonneg_right hl h.nonneg)

theorem comp {u : F → G} (k : NormJet u (f x) η) (h : NormJet f x ε) :
    NormJet (u ∘ f) x (η*(1+ε+ε^2)) := by
  have he := h.nonneg
  have hh := k.nonneg
  refine ⟨k.smooth.comp x h.smooth,k.value.trans (le_mul_of_one_le_right hh (by nlinarith)),?_,?_⟩
  · rw [fderiv_comp x (k.smooth.differentiableAt (by norm_num))
      (h.smooth.differentiableAt (by norm_num))]
    exact ((fderiv ℝ u (f x)).opNorm_comp_le _).trans
      (mul_le_mul k.first (h.first.trans (by nlinarith)) (norm_nonneg _) hh)
  · refine (norm_second_comp k.smooth h.smooth).trans ?_
    rw [mul_add,mul_add,mul_one]
    exact add_le_add ((mul_le_mul k.first h.second (norm_nonneg (LinkRound.second f x)) hh).trans (le_add_of_nonneg_left hh))
      (mul_le_mul k.second (pow_le_pow_left₀ (norm_nonneg _) h.first _) (by positivity) hh)

end NormJet
#print axioms NormJet.comp
end Closing.StripDomain
