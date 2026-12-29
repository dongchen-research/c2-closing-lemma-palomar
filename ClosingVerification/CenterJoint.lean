module

public import ClosingVerification.GlobalModel
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section
/-! Spatial C² composition with a topological perturbation parameter.
Joint continuity is tested at the inputs actually used in a composition.
This allows for radial extensions whose jet control is given on spheres. -/
noncomputable section
open Filter Set Function Topology
open scoped ContDiff UniformConvergence
namespace Closing.Center
variable {P E F G : Type} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Along (g : P → F → G) (X : P × E → F) (b : P × E) : Prop where
  smooth : ∀ᶠ z : P × E in 𝓝 b, ContDiffAt ℝ 2 (g z.1) (X z)
  value : ContinuousAt (fun z => g z.1 (X z)) b
  first : ContinuousAt (fun z => fderiv ℝ (g z.1) (X z)) b
  second : ContinuousAt (fun z => fderiv ℝ (fderiv ℝ (g z.1)) (X z)) b

abbrev Joint (f : P → E → F) (b : P × E) := Along f Prod.snd b

theorem first_diff {f : E → F} {x : E} (h : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ f x := h.differentiableAt (by decide)
theorem second_diff {f : E → F} {x : E} (h : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  (h.fderiv_right (m := 1) (by decide)).differentiableAt_one

open ContinuousLinearMap in
theorem second_comp {f : E → F} {g : F → G} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g (f x)) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) x =
    (compL ℝ E F G (fderiv ℝ g (f x))).comp (fderiv ℝ (fderiv ℝ f) x) +
      ((compL ℝ E F G).flip (fderiv ℝ f x)).comp
        ((fderiv ℝ (fderiv ℝ g) (f x)).comp (fderiv ℝ f x)) := by
  have he : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y) := by
    filter_upwards [hf.eventually (by decide),hf.continuousAt.eventually
      (hg.eventually (by decide))] with y hy hy'
    exact fderiv_comp y (first_diff hy') (first_diff hy)
  rw [he.fderiv_eq]
  exact (((second_diff hg).hasFDerivAt.comp x (first_diff hf).hasFDerivAt).clm_comp
    (second_diff hf).hasFDerivAt).fderiv

variable {f : P → E → F} {g : P → F → G} {b : P × E}

open ContinuousLinearMap in
set_option maxHeartbeats 800000 in
theorem Joint.post (hf : Joint f b)
    (hg : Along g (fun z : P × E => f z.1 z.2) b) :
    Joint (fun q => g q ∘ f q) b := by
  refine ⟨?_,hg.value,?_,?_⟩
  · filter_upwards [hf.smooth,hg.smooth] with z hz hz'
    exact hz'.comp z.2 hz
  · apply (hg.first.clm_comp hf.first).congr
    filter_upwards [hf.smooth,hg.smooth] with z hz hz'
    exact (fderiv_comp z.2 (first_diff hz') (first_diff hz)).symm
  · have h₁ := ((compL ℝ E F G).continuous.continuousAt.comp hg.first).clm_comp hf.second
    have h₂ := ((compL ℝ E F G).flip.continuous.continuousAt.comp hf.first).clm_comp
      (hg.second.clm_comp hf.first)
    apply (h₁.add h₂).congr
    filter_upwards [hf.smooth,hg.smooth] with z hz hz'
    exact (second_comp hz hz').symm

theorem Joint.comp (hf : Joint f b) (hg : Joint g (b.1,f b.1 b.2)) :
    Joint (fun q => g q ∘ f q) b := by
  have h : ContinuousAt (fun z : P × E => (z.1,f z.1 z.2)) b :=
    continuousAt_fst.prodMk_nhds hf.value
  exact hf.post ⟨h.eventually hg.smooth,hg.value.comp (f := fun z : P × E => (z.1,f z.1 z.2)) h,
    hg.first.comp (f := fun z : P × E => (z.1,f z.1 z.2)) h,
    hg.second.comp (f := fun z : P × E => (z.1,f z.1 z.2)) h⟩

theorem Joint.const {F₀ : E → F} (hf : ContDiffAt ℝ 2 F₀ b.2) :
    Joint (fun _ : P => F₀) b := by
  have hd := hf.fderiv_right (m := 1) (by decide)
  have hdd := hd.fderiv_right (m := 0) (by decide)
  exact ⟨continuousAt_snd.eventually (hf.eventually (by decide)),
    hf.continuousAt.comp continuousAt_snd,hd.continuousAt.comp continuousAt_snd,
    hdd.continuousAt.comp continuousAt_snd⟩

open Global

theorem jetAt (q : Diff) (x : M) : ContinuousAt (UniformFun.toFun (jets q)) x := by
  have he : Continuous embed :=
    (continuous_fst.subtypeVal).prodMk continuous_snd.subtypeVal
  have hd := (q.forward x).fderiv_right (m := 1) (by decide)
  have hdd := hd.fderiv_right (m := 0) (by decide)
  exact (hd.continuousAt.comp he.continuousAt).prodMk_nhds
    (hdd.continuousAt.comp he.continuousAt)

theorem jet_cont : Continuous (fun z : Diff × M => UniformFun.toFun (jets z.1) z.2) := by
  have hp : Continuous profile := continuous_induced_dom
  have hc : Continuous (fun z : Diff × M => jets z.1) := hp.fst.snd.comp continuous_fst
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (UniformFun.tendsto_iff_tendstoUniformly.mp (hc.tendsto z)).tendsto_comp
    (jetAt z.1 z.2) continuousAt_snd

theorem evaluate {X : Diff → E → M} {z : Diff × E}
    (hx : Joint (fun q => embed ∘ X q) z)
    (hX : ContinuousAt (fun w : Diff × E => X w.1 w.2) z) :
    Joint (fun q : Diff => embed ∘ q ∘ X q) z := by
  have he : Continuous embed :=
    (continuous_fst.subtypeVal).prodMk continuous_snd.subtypeVal
  have hj := jet_cont.continuousAt.comp (continuousAt_fst.prodMk_nhds hX)
  have hr : Along (fun q : Diff => radial q) (fun w => embed (X w.1 w.2)) z := by
    refine ⟨Eventually.of_forall (fun w => w.1.forward _),?_,hj.fst,hj.snd⟩
    simp only [radial_embed]
    exact he.continuousAt.comp (eval_cont.continuousAt.comp (continuousAt_fst.prodMk_nhds hX))
  have hh := hx.post hr
  simpa only [Function.comp_def,radial_embed] using hh

#print axioms jet_cont
#print axioms evaluate
end Closing.Center

