module

public import ClosingVerification.PassageCut

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]
/-! Project a single cutoff remainder onto the two blocks, including
the permutation of the coordinates in the unstable plane estimate. -/
noncomputable section
namespace Closing.Saddle
open Passage Filter Topology Set Metric Function
open scoped NNReal
set_option maxHeartbeats 1650000
variable {E F S U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
variable {ε : ℝ≥0}

structure Centered (f : E → F) (ε : ℝ≥0) : Prop extends ErrorBound f ε where
  jet : fderiv ℝ f 0 = 0

namespace Centered
variable {f : E → F}

theorem of_remainder (hr : Remainder f ε) (hj : fderiv ℝ f 0 = 0) :
    Centered f ε := by
  have h₀ := hr.small 0
  simp only [norm_zero,mul_zero,norm_le_zero_iff] at h₀
  exact ⟨⟨hr.smooth,h₀,hr.first,hr.second⟩,hj⟩

theorem remainder (h : Centered f ε) :
    Remainder f ε := by
  refine ⟨h.smooth,?_,h.first,h.second⟩
  intro x
  have hs := (show Convex ℝ (Set.univ : Set E) from convex_univ).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => Passage.df h.smooth y) (fun y _ => h.first y) (mem_univ 0) (mem_univ x)
  simpa [h.zero] using hs

theorem pre (h : Centered f ε) (A : S →L[ℝ] E) (ha : ‖A‖ ≤ 1) :
    Centered (f ∘ A) ε := by
  refine ⟨h.toErrorBound.pre A ha,?_⟩
  rw [fderiv_comp 0 (Passage.df h.smooth _) A.differentiableAt,map_zero,h.jet]
  ext x
  rfl

theorem post (h : Centered f ε) (A : F →L[ℝ] S) (ha : ‖A‖ ≤ 1) :
    Centered (A ∘ f) ε := by
  refine ⟨h.toErrorBound.post A ha,?_⟩
  rw [fderiv_comp 0 A.differentiableAt (Passage.df h.smooth _),h.jet]
  ext x
  simp

theorem halves {g : S × U → S × U} (h : Centered g ε)
    (hs : ∀ y, (g (0,y)).1 = 0) (hu : ∀ y, (g (y,0)).2 = 0) :
    Remainder (fun x => (g x).1) ε ∧ Remainder (fun x => (g x).2) ε ∧
    Plane (fun x => (g x).1) ε ∧ Plane (fun y : U × S => (g (y.2,y.1)).2) ε := by
  have hp := h.post (ContinuousLinearMap.fst ℝ S U) (ContinuousLinearMap.norm_fst_le _ _ _)
  have hq := h.post (ContinuousLinearMap.snd ℝ S U) (ContinuousLinearMap.norm_snd_le _ _ _)
  let I := ContinuousLinearEquiv.prodComm ℝ U S
  have hi : ‖I.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(x.2,x.1)‖ ≤ 1 * ‖x‖
    rw [one_mul,Prod.norm_def,Prod.norm_def,max_comm]
  have hw := hq.pre I.toContinuousLinearMap hi
  exact ⟨hp.remainder,hq.remainder,⟨hp.smooth,hs,hp.jet,hp.second⟩,
    ⟨hw.smooth,hu,hw.jet,hw.second⟩⟩

#print axioms halves
end Centered
end Closing.Saddle
