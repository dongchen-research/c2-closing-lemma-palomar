module

public import ClosingVerification.PassageBlocks
public import ClosingVerification.LinearStep

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Global C² remainders for a bounded trajectory in the moved chart.
All five plane conditions hold for the nonlinear part. The stable,
unstable and weak scalar estimates can therefore use the same extension. -/
noncomputable section
namespace Closing.Saddle
open Filter Topology Set Passage GraphGrowth
open scoped NNReal
set_option maxHeartbeats 1650000

variable {P X L T Z : Type} [TopologicalSpace P] {p : P}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure FlatPlanes (R : Space X L T Z → Space X L T Z) : Prop where
  s : ∀ y, (R (0,y)).1 = 0
  u : ∀ y, (R (y,0)).2 = 0
  l : ∀ x : Space X L T Z, x.1.2 = 0 → (R x).1.2 = 0
  z : ∀ x : Space X L T Z, x.2.2 = 0 → (R x).2.2 = 0
  fast : ∀ z, (R (0,0,z)).2.1 = 0

theorem FlatPlanes.mult {R : Space X L T Z → Space X L T Z}
    (h : FlatPlanes R) (χ : Space X L T Z → ℝ) : FlatPlanes (fun x => χ x • R x) := by
  refine ⟨fun y => ?_,fun y => ?_,fun x hx => ?_,fun x hx => ?_,fun z => ?_⟩ <;>
    simp only [Prod.smul_fst,Prod.smul_snd,h.s,h.u,h.fast,smul_zero]
  · rw [h.l x hx,smul_zero]
  · rw [h.z x hx,smul_zero]

theorem linear_remainder {f : Space X L T Z → Space X L T Z}
    (h : Invariant f) (hd : DifferentiableAt ℝ f 0) :
    FlatPlanes (fun x => f x - fderiv ℝ f 0 x) := by
  refine ⟨fun y => ?_,fun y => ?_,fun x hx => ?_,fun x hx => ?_,fun z => ?_⟩ <;>
    simp only [Prod.fst_sub,Prod.snd_sub]
  · rw [(h (0,y)).1.mpr rfl,(h.tangent hd (0,y)).1 rfl,sub_zero]
  · rw [(h (y,0)).2.1.mpr rfl,(h.tangent hd (y,0)).2.1 rfl,sub_zero]
  · rw [(h x).2.2.1.mpr hx,(h.tangent hd x).2.2.1 hx,sub_zero]
  · rw [(h x).2.2.2.1.mpr hx,(h.tangent hd x).2.2.2.1 hx,sub_zero]
  · rw [((h (0,0,z)).2.2.2.2.mpr ⟨rfl,rfl⟩).2,
      (h.tangent hd (0,0,z)).2.2.2.2 rfl rfl,sub_zero]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ L] [FiniteDimensional ℝ T]
    [FiniteDimensional ℝ Z]
theorem passage_normal {f : P → Space X L T Z → Space X L T Z}
    {A : Space X L T Z →L[ℝ] Space X L T Z} (h : RegularAt p f) (hn : f p = A)
    (hv : ∀ᶠ q in 𝓝 p, Invariant (f q))
    {ε : ℝ≥0} {R : ℝ} (he : 0 < ε) (hr : 0 < R) :
    ∀ᶠ q in 𝓝 p, ∃ u : Space X L T Z → Space X L T Z, Centered u ε ∧ FlatPlanes u ∧
      ∀ x, ‖x‖ ≤ R → f q x = fderiv ℝ (f q) 0 x + u x := by
  obtain ⟨χ,hχ,hc⟩ := passage_cut h hn (show 0 < (ε:ℝ) from he) hr
  have ht : ContinuousAt (fun q => (q,(0 : Space X L T Z))) p :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [hv,hc,ht.eventually (h 0).smooth] with q hq hq' hs
  specialize hq' hq.zero
  have hf : DifferentiableAt ℝ (f q) 0 := Center.first_diff hs
  refine ⟨_,Centered.of_remainder hq'.1 hq'.2,(linear_remainder hq hf).mult χ,?_⟩
  intro x hx
  rw [hχ x hx,one_smul,add_sub_cancel]

#print axioms passage_normal
end Closing.Saddle
