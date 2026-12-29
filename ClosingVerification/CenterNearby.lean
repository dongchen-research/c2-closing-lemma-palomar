module

public import ClosingVerification.CenterInverse

@[expose] public section
/-! A single parameterized inverse also has joint second jet continuity
at every nearby nominal input. The lower Lipschitz bound controls the
dependence of its value on both the perturbation and the target. -/
noncomputable section
open Set Filter Function Topology Metric
namespace Closing.Center
variable {P E : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : P} {x : E} {f g : P → E → E}

theorem Joint.lower_near (hf : Joint f (p,0)) (hn : f p =ᶠ[𝓝 0] id) :
    ∃ r > (0 : ℝ), ∀ᶠ q in 𝓝 p, ∀ u ∈ closedBall (0:E) r, ∀ v ∈ closedBall (0:E) r,
      ‖u - v‖ ≤ 2 * ‖f q u - f q v‖ := by
  have h0 : fderiv ℝ (f p) 0 = ContinuousLinearMap.id ℝ E :=
    hn.fderiv_eq.trans (hasFDerivAt_id _).fderiv
  have hc : ContinuousAt (fun z : P × E =>
      ContinuousLinearMap.id ℝ E - fderiv ℝ (f z.1) z.2) (p,0) :=
    continuousAt_const.sub hf.first
  have hsmall : ∀ᶠ z : P × E in 𝓝 (p,0),
      ‖ContinuousLinearMap.id ℝ E - fderiv ℝ (f z.1) z.2‖ < 1/2 :=
    hc.norm.eventually (gt_mem_nhds (by norm_num [h0]))
  obtain ⟨W,hw,V,hv,h⟩ := mem_nhds_prod_iff.mp (hf.smooth.and hsmall)
  obtain ⟨r,hr,hv'⟩ := nhds_basis_closedBall.mem_iff.mp hv
  refine ⟨r,hr,?_⟩
  filter_upwards [hw] with q hq
  have hh (x : E) (hx : x ∈ closedBall 0 r) : DifferentiableAt ℝ (f q) x ∧
      ‖ContinuousLinearMap.id ℝ E - fderiv ℝ (f q) x‖ ≤ 1/2 := by
    have hu := h (show (q,x) ∈ W ×ˢ V from ⟨hq,hv' hx⟩)
    exact ⟨first_diff hu.1,hu.2.le⟩
  intro u hu v hv
  have ht := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => ((hasFDerivAt_id x).sub (hh x hx).1.hasFDerivAt).hasFDerivWithinAt)
    (fun x hx => (hh x hx).2) hv hu
  change ‖(u - f q u) - (v - f q v)‖ ≤ 1/2 * ‖u-v‖ at ht
  rw [show (u - f q u) - (v - f q v) = (u-v) - (f q u - f q v) by abel] at ht
  linarith [norm_le_norm_sub_add (u-v) (f q u - f q v)]

private theorem inverse_cont {r : ℝ} (hf : Joint f (p,x)) (hn : f p x = x)
    (hg : g p x = x) (hx : x ∈ closedBall (0:E) r)
    (hs : ∀ᶠ z : P × E in 𝓝 (p,x), f z.1 (g z.1 z.2) = z.2 ∧
      g z.1 z.2 ∈ closedBall (0:E) r)
    (hl : ∀ᶠ q in 𝓝 p, ∀ u ∈ closedBall (0:E) r, ∀ v ∈ closedBall (0:E) r,
      ‖u - v‖ ≤ 2 * ‖f q u - f q v‖) :
    ContinuousAt (fun z : P × E => g z.1 z.2) (p,x) := by
  have ht : Tendsto (fun z : P × E => (z.1,x)) (𝓝 (p,x)) (𝓝 (p,x)) :=
    continuousAt_fst.prodMk_nhds tendsto_const_nhds
  have hc : ContinuousAt (fun z : P × E => f z.1 x) (p,x) := hf.value.tendsto.comp ht
  have hh : ContinuousAt (fun z : P × E => 2 * ‖z.2 - f z.1 x‖) (p,x) :=
    continuousAt_const.mul (continuousAt_snd.sub hc).norm
  change Tendsto (fun z : P × E => g z.1 z.2) (𝓝 (p,x)) (𝓝 (g p x))
  rw [hg,← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun z => 2 * ‖z.2 - f z.1 x‖) ?_ (by simpa [hn] using hh.tendsto)
  filter_upwards [hs,continuousAt_fst.eventually hl] with z hz hq
  have hb := hq _ hz.2 x hx
  rw [hz.1] at hb
  exact hb

/-- There is one branch, with joint continuity of all spatial jets
through order two at the entire nominal germ. -/
theorem Joint.inverse_nearby [CompleteSpace E] (hf : Joint f (p,0))
    (hn : f p =ᶠ[𝓝 0] id) (hc : ∀ᶠ x in 𝓝 0, Joint f (p,x)) :
    ∃ g : P → E → E, (∀ᶠ x in 𝓝 0, Joint g (p,x)) ∧
      (∀ᶠ z : P × E in 𝓝 (p,0), f z.1 (g z.1 z.2) = z.2 ∧ g z.1 (f z.1 z.2) = z.2) ∧
      g p =ᶠ[𝓝 0] id := by
  obtain ⟨g,hg,he,hi⟩ := Joint.inverse hf hn
  obtain ⟨r,hr,hl⟩ := Joint.lower_near hf hn
  have h0 : g p 0 = 0 := hi.self_of_nhds
  have hct : Tendsto (fun z : P × E => g z.1 z.2) (𝓝 (p,0)) (𝓝 0) := by
    have ht := hg.value.tendsto
    simpa [h0] using ht
  have hs : ∀ᶠ z : P × E in 𝓝 (p,0), f z.1 (g z.1 z.2) = z.2 ∧
      g z.1 z.2 ∈ closedBall (0:E) r :=
    (he.mono fun _ h => h.1).and (hct (closedBall_mem_nhds _ hr))
  have ht : Tendsto (fun y => (p,y)) (𝓝 (0 : E)) (𝓝 (p,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨g,?_,he,hi⟩
  filter_upwards [hc,hi,eventually_eventually_nhds.mpr hn,closedBall_mem_nhds (0:E) hr,
    ht.eventually (eventually_eventually_nhds.mpr hs),
    ht.eventually (eventually_eventually_nhds.mpr he)] with x hfx hgx hnx hx hsx hex
  change g p x = x at hgx
  have hn' : f p =ᶠ[𝓝 x] id := hnx
  have hc' := inverse_cont hfx hn'.self_of_nhds hgx hx hsx hl
  have ht' : Tendsto (fun z : P × E => (z.1,g z.1 z.2)) (𝓝 (p,x)) (𝓝 (p,x)) := by
    have hct' : ContinuousAt (fun z : P × E => (z.1,g z.1 z.2)) (p,x) :=
      continuousAt_fst.prodMk_nhds hc'
    simpa [hgx] using hct'.tendsto
  have hh : Joint f (p,g p x) := by rwa [hgx]
  have hin : (fderiv ℝ (f p) (g p x)).IsInvertible := by
    rw [hgx,hn'.fderiv_eq,(hasFDerivAt_id _).fderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
  apply inverse_joint hh hin hc'
  have hl' : ∀ᶠ z : P × E in 𝓝 (p,x), g z.1 (f z.1 z.2) = z.2 := hex.mono fun _ h => h.2
  filter_upwards [hsx,ht'.eventually (eventually_eventually_nhds.mpr hl')] with z hz hz'
  have hv : Tendsto (fun y => (z.1,y)) (𝓝 (g z.1 z.2)) (𝓝 (z.1,g z.1 z.2)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ⟨hz.1,hv.eventually hz'⟩

#print axioms Joint.lower_near
#print axioms Joint.inverse_nearby
end Closing.Center

