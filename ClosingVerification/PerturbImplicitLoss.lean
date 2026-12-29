module

public import ClosingVerification.PerturbImplicit

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Losses in the implicit solve. A change of the Hessian of the
comparison residual never enters the bound: this Hessian is constant. -/
noncomputable section
namespace Closing.PerturbImplicit
open Filter Topology Metric LinkRound
set_option maxHeartbeats 1100000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {P Q : F → F} {c b : F} {r N M ε : ℝ} {x : E}
    {g f : E → F} {L : E →L[ℝ] F}

theorem sub_apply' (a b : E →L[ℝ] F) (v : E) : (a-b) v = a v - b v := rfl

structure Identity (P : F → F) (f : E → F) (L : E →L[ℝ] F) (x : E) (N : ℝ) : Prop where
  pos : 0 ≤ N
  regular : ∀ v, ‖v‖ ≤ N*‖fderiv ℝ P (f x) v‖
  smooth : ContDiffAt ℝ 2 P (f x)
  branch : ContDiffAt ℝ 2 f x
  eq : P ∘ f =ᶠ[𝓝 x] L

namespace Identity
variable (h : Identity P f L x N)
include h

theorem first (v : E) : fderiv ℝ P (f x) (fderiv ℝ f x v) = L v := by
  have hd : fderiv ℝ (P ∘ f) x = fderiv ℝ L x := h.eq.fderiv_eq
  rw [fderiv_comp x (h.smooth.differentiableAt (by norm_num))
    (h.branch.differentiableAt (by norm_num)),L.fderiv] at hd
  exact congrArg (fun A : E →L[ℝ] F => A v) hd

theorem first_size (hl : ‖L‖ ≤ 1) : ‖fderiv ℝ f x‖ ≤ N := by
  apply ContinuousLinearMap.opNorm_le_bound _ h.pos
  intro v
  apply (h.regular _).trans
  rw [h.first]
  exact mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hl)) h.pos

theorem curvature (v w : E) :
    fderiv ℝ P (f x) (second f x v w) =
      -second P (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
  have hz : second (P ∘ f) x = 0 := h.eq.fderiv.fderiv_eq.trans (second_linear L x)
  have he := second_comp h.smooth h.branch v w
  rw [hz] at he
  exact eq_neg_of_add_eq_zero_left he.symm

theorem second_size (hl : ‖L‖ ≤ 1) : ‖second f x‖ ≤ ‖second P (f x)‖ * N^3 := by
  have hp := h.pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  apply (h.regular _).trans
  rw [h.curvature,norm_neg]
  have he (v : E) : ‖fderiv ℝ f x v‖ ≤ N*‖v‖ :=
    ((fderiv ℝ f x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h.first_size hl) (norm_nonneg _))
  apply (mul_le_mul_of_nonneg_left (norm_second _ _ _ _) hp).trans
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left (he v) (by positivity)) (he w) (norm_nonneg _) (by positivity)) hp).trans ?_
  apply le_of_eq
  ring

theorem first_diff {K : ℝ} (h₀ : Identity Q g L x K) (hl : ‖L‖ ≤ 1) :
    ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ N * ‖fderiv ℝ P (f x) - fderiv ℝ Q (g x)‖ * K := by
  have hp := h.pos
  have hk := h₀.pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (h.regular _).trans
  rw [sub_apply',map_sub,h.first,← h₀.first,norm_sub_rev]
  let A := fderiv ℝ P (f x) - fderiv ℝ Q (g x)
  have hb := (A.le_opNorm (fderiv ℝ g x v)).trans (mul_le_mul_of_nonneg_left
    (((fderiv ℝ g x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h₀.first_size hl)
      (norm_nonneg _))) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hb hp).trans_eq (by unfold A; ring)

end Identity

theorem bilinear_bound (A : F →L[ℝ] F →L[ℝ] G) (B C : E →L[ℝ] F) (v w : E) :
    ‖A (B v) (C w)‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖v‖ * ‖w‖ := by
  apply ((A (B v)).le_opNorm _).trans
  have hb := (A.le_opNorm (B v)).trans (mul_le_mul_of_nonneg_left (B.le_opNorm v)
    (norm_nonneg _))
  exact (mul_le_mul hb (C.le_opNorm w) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem bilinear_diff (A B : F →L[ℝ] F →L[ℝ] G) (U V : E →L[ℝ] F) (v w : E) :
    ‖A (U v) (U w) - B (V v) (V w)‖ ≤
      (‖A-B‖ * ‖U‖^2 + ‖B‖ * ‖U-V‖ * (‖U‖ + ‖V‖)) * ‖v‖ * ‖w‖ := by
  have he : A (U v) (U w) - B (V v) (V w) =
      (A-B) (U v) (U w) + B ((U-V) v) (U w) + B (V v) ((U-V) w) := by
    simp only [sub_apply',map_sub]
    abel
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (bilinear_bound (A-B) U U v w) (bilinear_bound B (U-V) U v w)))
    (bilinear_bound B V (U-V) v w))).trans_eq (by ring)

theorem Identity.second_diff {K : ℝ} (h : Identity P f L x N) (h₀ : Identity Q g L x K) :
    ‖second f x - second g x‖ ≤ N *
      (‖fderiv ℝ P (f x) - fderiv ℝ Q (g x)‖ * ‖second g x‖ +
      (‖second P (f x) - second Q (g x)‖ * ‖fderiv ℝ f x‖^2 +
        ‖second Q (g x)‖ * ‖fderiv ℝ f x - fderiv ℝ g x‖ *
          (‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖))) := by
  have hp := h.pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  apply (h.regular _).trans
  let A := fderiv ℝ P (f x) - fderiv ℝ Q (g x)
  let B := second P (f x) (fderiv ℝ f x v) (fderiv ℝ f x w)
  let C := second Q (g x) (fderiv ℝ g x v) (fderiv ℝ g x w)
  have he : fderiv ℝ P (f x) ((second f x - second g x) v w) =
      -(A (second g x v w) + (B-C)) := by
    simp only [A,B,C,sub_apply',map_sub,h.curvature,h₀.curvature]
    abel
  rw [he,norm_neg]
  have hb := (A.le_opNorm (second g x v w)).trans
    (mul_le_mul_of_nonneg_left (norm_second _ _ _ _) (norm_nonneg _))
  have hc := bilinear_diff (second P (f x)) (second Q (g x)) (fderiv ℝ f x) (fderiv ℝ g x) v w
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb hc)) hp).trans_eq
    (by unfold A; ring)

#print axioms Identity.first_diff
#print axioms Identity.second_diff

variable [FiniteDimensional ℝ F]

structure Loss (f g : E → F) (x : E) (N M ε : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  value : ‖f x-g x‖ ≤ 2*N*ε
  first : ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ 6*M*N^3*ε
  second : ‖LinkRound.second f x - LinkRound.second g x‖ ≤ 50*M^2*N^5*ε
  first_size : ‖fderiv ℝ f x‖ ≤ 2*N
  second_size : ‖LinkRound.second f x‖ ≤ 16*M*N^3

theorem Tube.implicit_loss (h : Tube P Q (g x) (L x) r N M ε)
    (hg : ContDiffAt ℝ 2 g x) (he : Q ∘ g =ᶠ[𝓝 x] L) (hl : ‖L‖ ≤ 1) :
    Loss (branch P g L r) g x N M ε := by
  let f := branch P g L r
  obtain ⟨hf,h₁⟩ := h.smooth_branch hg.continuousAt
  have hn := h.scale_pos
  have hm := h.bound_pos
  have hε := h.nonneg
  have hu : f x ∈ closedBall (g x) r := h.chosen
  have hc : Identity P f L x (2*N) :=
    ⟨by positivity,h.lower hu,h.smooth _ hu,hf,h₁⟩
  have hd : Identity Q g L x N := ⟨hn.le,h.regular,
    h.reference _ (mem_closedBall_self h.radius.le),hg,he⟩
  have hv : ‖f x-g x‖ ≤ 2*N*ε := h.solution.2.1
  have ha : ‖fderiv ℝ P (f x) - fderiv ℝ Q (g x)‖ ≤ 3*M*N*ε := by
    have ht := (h.variation hu).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hm.le))
    have hm' : 1 ≤ M*N := one_le_mul_of_one_le_of_one_le h.bound h.scale
    linarith only [ht,mul_le_mul_of_nonneg_right hm' hε]
  have hb : ‖second P (f x) - second Q (g x)‖ ≤ ε := by
    rw [← h.constant (f x) hu]
    exact h.second_error _ hu
  have hd₁ : ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ 6*M*N^3*ε := by
    apply (hc.first_diff hd hl).trans
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity))
      hn.le).trans_eq (by ring)
  have hq := h.size
  have hd₂ := (hd.second_size hl).trans (mul_le_mul_of_nonneg_right hq (by positivity))
  have hf₁ := hc.first_size hl
  refine ⟨hf,hv,hd₁,?_,hf₁,?_⟩
  · apply (hc.second_diff hd).trans
    have he₁ := mul_le_mul ha hd₂ (by positivity) (by positivity)
    have he₂ := mul_le_mul hb (pow_le_pow_left₀ (by positivity) hf₁ 2)
      (by positivity) hε
    have he₃ := mul_le_mul (mul_le_mul hq hd₁ (by positivity) hm.le)
      (add_le_add hf₁ (hd.first_size hl)) (by positivity) (by positivity)
    apply (mul_le_mul_of_nonneg_left (add_le_add he₁ (add_le_add he₂ he₃)) (by positivity : 0 ≤ 2*N)).trans
    have h₂ : N^3 ≤ M^2*N^5 :=
      (pow_le_pow_right₀ h.scale (by decide : (3:ℕ) ≤ 5)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.bound))
    linarith only [mul_le_mul_of_nonneg_right h₂ hε]
  · apply (hc.second_size hl).trans
    have he₁ : ε ≤ 1 := by
      have ht : ε ≤ N*ε := le_mul_of_one_le_left hε h.scale
      linarith only [ht,h.small,hε,show 0 ≤ N*M*r by have := h.radius; positivity]
    have hb' : ‖second P (f x)‖ ≤ 2*M := by
      linarith only [norm_le_norm_sub_add (second P (f x)) (second Q (g x)),hb,hq,he₁,h.bound]
    exact (mul_le_mul_of_nonneg_right hb' (by positivity)).trans_eq (by ring)

#print axioms Tube.implicit_loss
end Closing.PerturbImplicit

