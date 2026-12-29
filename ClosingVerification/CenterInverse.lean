module

public import ClosingVerification.CenterJoint
public import ClosingVerification.CenterImplicit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section
/-! A simultaneous inverse in mixed coordinates. On a compact convex
box where the nominal map is the identity, the inverse branch for every
nearby perturbation is selected by the same restriction. -/
noncomputable section
open Filter Set Function Topology Metric
open scoped ContDiff
namespace Closing.Center
variable {P E : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {p : P} {x : E} {K : Set E}

theorem differentiate_inverse {f g : E → E} (h : ContDiffAt ℝ 2 f x)
    (hi : (fderiv ℝ f x).IsInvertible) (hg : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    ContDiffAt ℝ 2 g (f x) ∧ fderiv ℝ g (f x) = (fderiv ℝ f x).inverse := by
  obtain ⟨A,hA⟩ := hi
  have ha : HasFDerivAt f (A : E →L[ℝ] E) x := by
    rw [hA]
    exact (first_diff h).hasFDerivAt
  have hs := h.hasStrictFDerivAt ha (by decide)
  refine ⟨(h.to_localInverse ha (by decide)).congr_of_eventuallyEq
    (hs.localInverse_unique hg),?_⟩
  rw [(hs.to_local_left_inverse hg).hasFDerivAt.fderiv,←hA]
  simp

variable {f g : P → E → E}

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 800000 in
theorem inverse_joint (hf : Joint f (p,g p x))
    (hi : (fderiv ℝ (f p) (g p x)).IsInvertible)
    (hc : ContinuousAt (fun z : P × E => g z.1 z.2) (p,x))
    (he : ∀ᶠ z : P × E in 𝓝 (p,x), f z.1 (g z.1 z.2) = z.2 ∧
      ∀ᶠ y in 𝓝 (g z.1 z.2), g z.1 (f z.1 y) = y) :
    Joint g (p,x) := by
  let X := fun z : P × E => (z.1,g z.1 z.2)
  have ht : Tendsto X (𝓝 (p,x)) (𝓝 (p,g p x)) := continuousAt_fst.prodMk_nhds hc
  let L := fun z : P × E => fderiv ℝ (f z.1) (g z.1 z.2)
  have hL : ContinuousAt L (p,x) := hf.first.tendsto.comp ht
  have hD : ContinuousAt (fun z : P × E => fderiv ℝ (fderiv ℝ (f z.1)) (g z.1 z.2)) (p,x) :=
    hf.second.tendsto.comp ht
  have he' : ∀ᶠ z : P × E in 𝓝 (p,x), ContDiffAt ℝ 2 (g z.1) z.2 ∧
      fderiv ℝ (g z.1) z.2 = (L z).inverse ∧ ContDiffAt ℝ 2 (f z.1) (g z.1 z.2) ∧
      (L z).IsInvertible := by
    filter_upwards [he,ht.eventually hf.smooth,hL.eventually hi.eventually_nhds]
      with z hz h₁ h₂
    have hh := differentiate_inverse h₁ h₂ hz.2
    rw [hz.1] at hh
    exact ⟨hh.1,hh.2,h₁,h₂⟩
  have hI : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (L (p,x)) :=
    hi.contDiffAt_map_inverse
  have h₁ : ContinuousAt (fun z : P × E => fderiv ℝ (g z.1) z.2) (p,x) :=
    (hI.continuousAt.comp hL).congr (he'.mono fun _ hz => hz.2.1.symm)
  refine ⟨he'.mono (fun _ hz => hz.1),hc,h₁,?_⟩
  have h₂ := ((hI.fderiv_right (m := 0) (by decide)).continuousAt.comp hL).clm_comp
    (hD.clm_comp h₁)
  apply h₂.congr
  filter_upwards [eventually_eventually_nhds.mpr he'] with z hz
  have h₃ : fderiv ℝ (g z.1) =ᶠ[𝓝 z.2] ContinuousLinearMap.inverse ∘
      fderiv ℝ (f z.1) ∘ g z.1 := by
    have hv : Tendsto (fun y => (z.1,y)) (𝓝 z.2) (𝓝 z) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (hv.eventually hz).mono fun _ h => h.2.1
  have hi' : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (L z) :=
    hz.self_of_nhds.2.2.2.contDiffAt_map_inverse
  rw [h₃.fderiv_eq]
  exact ((hi'.differentiableAt_one.hasFDerivAt.comp z.2
    ((second_diff hz.self_of_nhds.2.2.1).hasFDerivAt.comp z.2
      (first_diff hz.self_of_nhds.1).hasFDerivAt)).fderiv).symm

omit [CompleteSpace E] in
private theorem near_id (hf : Joint f (p,0)) (hn : f p =ᶠ[𝓝 0] id) :
    ∀ᶠ z : P × E in 𝓝 (p,0), DifferentiableAt ℝ (f z.1) z.2 ∧
      ‖ContinuousLinearMap.id ℝ E - fderiv ℝ (f z.1) z.2‖ ≤ 1/2 := by
  have h0 : fderiv ℝ (f p) 0 = ContinuousLinearMap.id ℝ E :=
    hn.fderiv_eq.trans (hasFDerivAt_id _).fderiv
  have hc : ContinuousAt (fun z : P × E =>
      ContinuousLinearMap.id ℝ E - fderiv ℝ (f z.1) z.2) (p,0) :=
    continuousAt_const.sub hf.first
  have hh := hc.norm.eventually (gt_mem_nhds
    (show ‖ContinuousLinearMap.id ℝ E - fderiv ℝ (f p) 0‖ < 1/2 by norm_num [h0]))
  filter_upwards [hf.smooth,hh] with z hz ht
  exact ⟨first_diff hz,ht.le⟩

omit [CompleteSpace E] in
theorem Joint.injective_near (hf : Joint f (p,0)) (hn : f p =ᶠ[𝓝 0] id) :
    ∃ r > (0 : ℝ), ∀ᶠ q in 𝓝 p, InjOn (f q) (closedBall 0 r) := by
  obtain ⟨W,hw,V,hv,h⟩ := mem_nhds_prod_iff.mp (near_id hf hn)
  obtain ⟨r,hr,hv'⟩ := nhds_basis_closedBall.mem_iff.mp hv
  refine ⟨r,hr,?_⟩
  filter_upwards [hw] with q hq
  have hh (x : E) (hx : x ∈ closedBall 0 r) : DifferentiableAt ℝ (f q) x ∧
      ‖ContinuousLinearMap.id ℝ E - fderiv ℝ (f q) x‖ ≤ 1/2 :=
    h (show (q,x) ∈ W ×ˢ V from ⟨hq,hv' hx⟩)
  intro x hx y hy hxy
  have ht := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => ((hasFDerivAt_id x).sub (hh x hx).1.hasFDerivAt).hasFDerivWithinAt)
    (fun x hx => (hh x hx).2) hx hy
  change ‖(y - f q y) - (x - f q x)‖ ≤ 1/2 * ‖y-x‖ at ht
  rw [hxy,sub_sub_sub_cancel_right] at ht
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))).symm

set_option maxHeartbeats 500000 in
theorem Joint.right_inverse_near (hf : Joint f (p,0)) (hn : f p =ᶠ[𝓝 0] id) :
    ∃ g : P → E → E, g p 0 = 0 ∧ ContinuousAt (fun z : P × E => g z.1 z.2) (p,0) ∧
      ∀ᶠ z : P × E in 𝓝 (p,0), f z.1 (g z.1 z.2) = z.2 := by
  let F (z : P × E) (u : E) := u - f z.1 u + z.2
  have h0 : f p 0 = 0 := hn.self_of_nhds
  have hv : F (p,0) 0 = 0 := by simp [F,h0]
  have ht₀ : Tendsto (fun z : P × E => (z.1,(0 : E))) (𝓝 (p,0)) (𝓝 (p,0)) :=
    continuousAt_fst.prodMk_nhds tendsto_const_nhds
  have hc0 : ContinuousAt (fun z : P × E => f z.1 0) (p,0) :=
    hf.value.tendsto.comp ht₀
  have hc : ContinuousAt (fun z => F z 0) (p,0) :=
    (continuousAt_const.sub hc0).add continuousAt_snd
  have ht : Tendsto (fun z : (P × E) × E => (z.1.1,z.2))
      (𝓝 ((p,0),0)) (𝓝 (p,0)) :=
    continuousAt_fst.fst.prodMk_nhds continuousAt_snd
  have hd : ∀ᶠ z : (P × E) × E in 𝓝 ((p,0),0),
      DifferentiableAt ℝ (F z.1) z.2 ∧ ‖fderiv ℝ (F z.1) z.2‖ ≤ 1/2 := by
    filter_upwards [ht.eventually (near_id hf hn)] with z hz
    have hh : HasFDerivAt (F z.1)
        (ContinuousLinearMap.id ℝ E - fderiv ℝ (f z.1.1) z.2) z.2 :=
      ((hasFDerivAt_id z.2).sub hz.1.hasFDerivAt).add_const z.1.2
    exact ⟨hh.differentiableAt, by rw [hh.fderiv]; exact hz.2⟩
  obtain ⟨u,hu,hcu,hfix⟩ := local_fixed F hv hc hd
  refine ⟨fun q y => u (q,y),hu,hcu,?_⟩
  filter_upwards [hfix] with z hz
  change f z.1 (u z) = z.2
  have hh : u z - f z.1 (u z) + z.2 = u z := hz.1
  simpa using (eq_sub_of_add_eq hh)

/-- Perturbing a local identity in space yields a single local inverse
branch. Its value, first derivative and second derivative are jointly
continuous at the original parameter and the origin. -/
theorem Joint.inverse (hf : Joint f (p,0)) (hn : f p =ᶠ[𝓝 0] id) :
    ∃ g : P → E → E, Joint g (p,0) ∧
      (∀ᶠ z : P × E in 𝓝 (p,0), f z.1 (g z.1 z.2) = z.2 ∧ g z.1 (f z.1 z.2) = z.2) ∧
      g p =ᶠ[𝓝 0] id := by
  obtain ⟨g,hg,hc,hr⟩ := Joint.right_inverse_near hf hn
  obtain ⟨r,hpos,hin⟩ := Joint.injective_near hf hn
  have ht : Tendsto (fun z : P × E => (z.1,f z.1 z.2)) (𝓝 (p,0)) (𝓝 (p,0)) := by
    have h0 : f p 0 = 0 := hn.self_of_nhds
    have hct : ContinuousAt (fun z : P × E => (z.1,f z.1 z.2)) (p,0) :=
      continuousAt_fst.prodMk_nhds hf.value
    simpa [h0] using hct.tendsto
  have hg' : Tendsto (fun z : P × E => (z.1,g z.1 z.2)) (𝓝 (p,0)) (𝓝 (p,0)) := by
    have hct : ContinuousAt (fun z : P × E => (z.1,g z.1 z.2)) (p,0) :=
      continuousAt_fst.prodMk_nhds hc
    simpa [hg] using hct.tendsto
  have hb : ∀ᶠ z : P × E in 𝓝 (p,0), z.2 ∈ closedBall (0 : E) r :=
    continuousAt_snd (closedBall_mem_nhds (0 : E) hpos)
  have hl : ∀ᶠ z : P × E in 𝓝 (p,0), g z.1 (f z.1 z.2) = z.2 := by
    filter_upwards [continuousAt_fst.eventually hin,ht.eventually hr,hb,
      ht.eventually (hg'.eventually hb)] with z hz he hy hy'
    exact hz hy' hy he
  refine ⟨g,?_,hr.and hl,?_⟩
  · have hh : Joint f (p,g p 0) := by rwa [hg]
    have hi : (fderiv ℝ (f p) (g p 0)).IsInvertible := by
      rw [hg,hn.fderiv_eq,(hasFDerivAt_id _).fderiv]
      exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
    apply inverse_joint hh hi hc
    filter_upwards [hr,hg'.eventually (eventually_eventually_nhds.mpr hl)] with z hz hh'
    have hv : Tendsto (fun y => (z.1,y)) (𝓝 (g z.1 z.2)) (𝓝 (z.1,g z.1 z.2)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact ⟨hz,hv.eventually hh'⟩
  · have ht' : Tendsto (fun y => (p,y)) (𝓝 (0 : E)) (𝓝 (p,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht'.eventually hl,hn] with y hy he
    change g p (f p y) = y at hy
    rwa [he] at hy

#print axioms inverse_joint
#print axioms Joint.inverse
end Closing.Center

