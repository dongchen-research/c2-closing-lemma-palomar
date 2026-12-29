module

public import ClosingVerification.LinkHessian
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! The quantitative inverse step in Lemma 5.1. Include the independent
input as the first block, so the square residual has the form
(z,w) ↦ (z,P(z,w)). Compare its inverse along the linear slice (z,0).
All estimates use the same constants for every member of a family. -/
noncomputable section
namespace Closing.PerturbImplicit
open Filter Topology Set Metric LinkRound
open scoped NNReal
set_option maxHeartbeats 1050000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P Q : F → F} {c b u v : F} {r N M ε : ℝ}

structure Tube (P Q : F → F) (c b : F) (r N M ε : ℝ) : Prop where
  radius : 0 < r
  scale : 1 ≤ N
  bound : 1 ≤ M
  nonneg : 0 ≤ ε
  small : 2*N*(ε+M*r) ≤ 1
  move : 8*N*ε < r
  base : Q c = b
  regular : ∀ v, ‖v‖ ≤ N * ‖fderiv ℝ Q c v‖
  smooth : ∀ w ∈ closedBall c r, ContDiffAt ℝ 2 P w
  reference : ∀ w ∈ closedBall c r, ContDiffAt ℝ 2 Q w
  constant : ∀ w ∈ closedBall c r, second Q w = second Q c
  size : ‖second Q c‖ ≤ M
  value : ‖P c - Q c‖ ≤ ε
  first : ∀ w ∈ closedBall c r, ‖fderiv ℝ P w - fderiv ℝ Q w‖ ≤ ε
  second_error : ∀ w ∈ closedBall c r, ‖second P w - second Q w‖ ≤ ε

theorem bijective {A : F →L[ℝ] F} [FiniteDimensional ℝ F]
    (h : ∀ v, ‖v‖ ≤ N * ‖A v‖) :
    ∃ e : F ≃L[ℝ] F, (e : F →L[ℝ] F) = A := by
  have hi : Function.Injective A.toLinearMap := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    change A v = 0 at hv
    have hh := h v
    rw [hv,norm_zero,mul_zero] at hh
    exact norm_le_zero_iff.mp hh
  exact ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap hi).toContinuousLinearEquiv,rfl⟩

def pick (P : F → F) (c b : F) (r : ℝ) : F := by
  classical
  exact if h : ∃ x, dist x c ≤ r/2 ∧ P x = b then h.choose else c

namespace Tube
variable (h : Tube P Q c b r N M ε)
include h

theorem scale_pos : 0 < N := zero_lt_one.trans_le h.scale
theorem bound_pos : 0 < M := zero_lt_one.trans_le h.bound

theorem variation (hu : u ∈ closedBall c r) :
    ‖fderiv ℝ P u - fderiv ℝ Q c‖ ≤ ε + M*‖u-c‖ := by
  have hb (x : F) (hx : x ∈ closedBall c r) : ‖second Q x‖ ≤ M := by
    rw [h.constant x hx]
    exact h.size
  exact (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ Q u) _).trans
    (add_le_add (h.first u hu)
      ((convex_closedBall c r).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => ((h.reference x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
          (by norm_num)) hb (mem_closedBall_self h.radius.le) hu))

theorem half (hu : u ∈ closedBall c r) (v : F) :
    N*‖fderiv ℝ Q c v - fderiv ℝ P u v‖ ≤ 1/2*‖v‖ := by
  have hm : ‖fderiv ℝ Q c - fderiv ℝ P u‖ ≤ ε+M*r := by
    rw [norm_sub_rev]
    exact (h.variation hu).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using mem_closedBall.mp hu) h.bound_pos.le))
  have hk := ((fderiv ℝ Q c - fderiv ℝ P u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left hk h.scale_pos.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [h.small]) (norm_nonneg _)

theorem lower (hu : u ∈ closedBall c r) (v : F) :
    ‖v‖ ≤ 2*N * ‖fderiv ℝ P u v‖ := by
  have hv := (h.regular v).trans (mul_le_mul_of_nonneg_left
    (norm_le_norm_sub_add _ (fderiv ℝ P u v)) h.scale_pos.le)
  linarith only [hv,h.half hu v]

theorem contraction {D : F ≃L[ℝ] F} (he : (D : F →L[ℝ] F) = fderiv ℝ Q c) :
    LipschitzOnWith (1/2 : ℝ≥0) (fun x => x - D.symm (P x - b)) (closedBall c r) := by
  let T := fun x => x - D.symm (P x - b)
  have hd (x : F) (hx : x ∈ closedBall c r) :
      HasFDerivAt T (ContinuousLinearMap.id ℝ F -
        (D.symm : F →L[ℝ] F).comp (fderiv ℝ P x)) x :=
    (hasFDerivAt_id x).sub (D.symm.toContinuousLinearMap.hasFDerivAt.comp x
      (((h.smooth x hx).differentiableAt (by norm_num)).hasFDerivAt.sub_const b))
  have hb (x : F) (hx : x ∈ closedBall c r) : ‖fderiv ℝ T x‖ ≤ (1/2:ℝ) := by
    rw [(hd x hx).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    change ‖v - D.symm (fderiv ℝ P x v)‖ ≤ _
    apply (h.regular _).trans
    have heq : ∀ k, fderiv ℝ Q c k = D k := fun k => by rw [← he]; rfl
    rw [heq,map_sub,D.apply_symm_apply,← heq]
    exact h.half hx v
  exact (convex_closedBall c r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x hx => (hd x hx).differentiableAt) (fun x hx => by exact_mod_cast hb x hx)

variable [FiniteDimensional ℝ F]

theorem exists_unique :
    ∃ u, P u = b ∧ ‖u-c‖ ≤ 2*N*ε ∧
      ∀ v ∈ closedBall c r, P v = b → v = u := by
  let := FiniteDimensional.completeSpace ℝ F
  obtain ⟨D,he⟩ := bijective h.regular
  let T := fun x => x - D.symm (P x - b)
  let K := closedBall c r
  have h₀ : c ∈ K := mem_closedBall_self h.radius.le
  have hd : dist (T c) c ≤ N*ε := by
    rw [dist_eq_norm]
    unfold T
    rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    apply (h.regular _).trans
    rw [← he]
    change N * ‖D (D.symm (P c-b))‖ ≤ _
    rw [D.apply_symm_apply,← h.base]
    exact mul_le_mul_of_nonneg_left h.value h.scale_pos.le
  have hl (x : F) (hx : x ∈ K) (y : F) (hy : y ∈ K) :
      dist (T x) (T y) ≤ 1/2*dist x y := by
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
      (h.contraction he).dist_le_mul x hx y hy
  have hm : MapsTo T K K := by
    intro x hx
    change dist (T x) c ≤ r
    exact (dist_triangle _ (T c) _).trans (by
      linarith only [h.move,h.radius,hd,hl x hx c h₀,mem_closedBall.mp hx])
  have hf : ContractingWith (1/2 : ℝ≥0) (hm.restrict T K K) :=
    ⟨by norm_num,fun x y => (h.contraction he) x.property y.property⟩
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hf h₀ (edist_ne_top _ _)
  have hi : T x = x := hfix
  have hp : P x = b := by
    have hh : D.symm (P x - b) = 0 := sub_eq_self.mp hi
    exact sub_eq_zero.mp (D.symm.injective (hh.trans (map_zero _).symm))
  refine ⟨x,hp,?_,?_⟩
  · have hb := dist_triangle (T x) (T c) c
    have hl' := hl x hx c h₀
    rw [hi] at hb hl'
    rw [← dist_eq_norm]
    linarith only [hd,hb,hl']
  · intro v hv hv'
    have hw : T v = v := by simp [T,hv']
    have hh := hl v hv x hx
    rw [hw,hi] at hh
    exact dist_le_zero.mp (by linarith)

theorem unique (hu : u ∈ closedBall c r) (hv : v ∈ closedBall c r)
    (h₁ : P u = b) (h₂ : P v = b) : u = v := by
  obtain ⟨w,_,_,hw⟩ := h.exists_unique
  exact (hw u hu h₁).trans (hw v hv h₂).symm

theorem solution :
    P (pick P c b r) = b ∧ ‖pick P c b r-c‖ ≤ 2*N*ε ∧
    ∀ v ∈ closedBall c r, P v = b → v = pick P c b r := by
  obtain ⟨x,hx,hv,hu⟩ := h.exists_unique
  have he : ∃ y, dist y c ≤ r/2 ∧ P y = b :=
    ⟨x,by rw [dist_eq_norm]; linarith [h.move,h.radius],hx⟩
  have hm := hu he.choose (mem_closedBall.mpr
    (he.choose_spec.1.trans (by linarith [h.radius]))) he.choose_spec.2
  rw [pick,dite_eq_left he,hm]
  exact ⟨hx,hv,hu⟩

theorem interior : pick P c b r ∈ ball c (r/4) := by
  rw [mem_ball,dist_eq_norm]
  linarith only [h.solution.2.1,h.move]

theorem chosen : pick P c b r ∈ closedBall c r :=
  mem_closedBall.mpr ((mem_ball.mp h.interior).le.trans (by linarith [h.radius]))

end Tube

def branch (P : F → F) (g : E → F) (L : E →L[ℝ] F) (r : ℝ) (x : E) : F :=
  pick P (g x) (L x) r

variable [FiniteDimensional ℝ F] {x : E} {g : E → F} {L : E →L[ℝ] F}

theorem Tube.smooth_branch (h : Tube P Q (g x) (L x) r N M ε) (hg : ContinuousAt g x) :
    ContDiffAt ℝ 2 (branch P g L r) x ∧ P ∘ branch P g L r =ᶠ[𝓝 x] L := by
  let := FiniteDimensional.completeSpace ℝ F
  let u := branch P g L r x
  have h₀ : P u = L x := h.solution.1
  have hi : dist u (g x) < r/4 := mem_ball.mp h.interior
  obtain ⟨D,he⟩ := bijective (h.lower h.chosen)
  have hf : ContDiffAt ℝ 2 P u := h.smooth _ h.chosen
  have hd : HasFDerivAt P (D : F →L[ℝ] F) u := by
    rw [he]
    exact (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hs := hf.hasStrictFDerivAt hd (by norm_num)
  obtain ⟨k,hk,hc,hr⟩ : ∃ k : F → F, ContDiffAt ℝ 2 k (P u) ∧
      k (P u) = u ∧ ∀ᶠ y in 𝓝 (P u), P (k y) = y :=
    ⟨_,hf.to_localInverse hd (by norm_num),hs.localInverse_apply_image,hs.eventually_right_inverse⟩
  rw [h₀] at hk hc hr
  have h₁ := hk.comp x L.contDiff.contDiffAt
  have h₂ : ∀ᶠ y in 𝓝 x, dist (k (L y)) (g y) < r/2 :=
    (h₁.continuousAt.dist hg).eventually (gt_mem_nhds (by
      rw [Function.comp_apply,hc]
      linarith [h.radius]))
  have h₃ : ∀ᶠ y in 𝓝 x, dist (g y) (g x) < r/4 :=
    hg.eventually (ball_mem_nhds _ (by linarith [h.radius]))
  have h₄ := L.continuous.continuousAt.eventually hr
  have h₅ : branch P g L r =ᶠ[𝓝 x] k ∘ L := by
    filter_upwards [h₂,h₃,h₄] with y hky hgy hpy
    have hex : ∃ z, dist z (g y) ≤ r/2 ∧ P z = L y := ⟨k (L y),hky.le,hpy⟩
    rw [branch,pick,dite_eq_left hex,Function.comp_apply]
    have mem (z : F) (hz : dist z (g y) ≤ r/2) : z ∈ closedBall (g x) r :=
      mem_closedBall.mpr ((dist_triangle _ (g y) _).trans (by linarith [h.radius]))
    obtain ⟨D₀,hD₀⟩ := bijective h.regular
    have htt := h.contraction hD₀
    have hq := htt.dist_le_mul hex.choose (mem _ hex.choose_spec.1) _ (mem _ hky.le)
    rw [hex.choose_spec.2,hpy] at hq
    have hz (a b d : F) (h : dist (a-d) (b-d) ≤ ((1/2:ℝ≥0):ℝ)*dist a b) : a = b := by
      rw [dist_sub_right] at h
      norm_num at h
      exact dist_le_zero.mp (by linarith)
    exact hz _ _ _ hq
  refine ⟨h₁.congr_of_eventuallyEq h₅,?_⟩
  filter_upwards [h₄,h₅] with y hy hfy
  rw [Function.comp_apply,hfy]
  exact hy

#print axioms Tube.smooth_branch
#print axioms Tube.solution
end Closing.PerturbImplicit

