module

public import ClosingVerification.C2Atlas
public import ClosingVerification.C2Diffeomorph

@[expose] public section
/-! The identity on maps identifies the radial model with Mathlib's
C² diffeomorphisms equipped with the ordinary chart topology. -/
noncomputable section
open Filter Set Function Topology
open scoped ContDiff Manifold
namespace Closing.Charts
open Global
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

private theorem atlasTests_map {S T : Type} (u : T → M → M) (f : S → T) :
    @Continuous S T (atlasTests (u ∘ f)) (atlasTests u) f := by
  unfold atlasTests tests
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨i,K,W,hK,hW,rfl⟩
  exact TopologicalSpace.GenerateOpen.basic _ ⟨i,K,W,hK,hW,rfl⟩

/-- The test maps are the intrinsic diffeomorphisms themselves. -/
@[instance_reducible] def intrinsicTopology : TopologicalSpace Intrinsic :=
  atlasTests (fun g : Intrinsic => (g : M → M))

theorem bundle_continuous :
    @Continuous Diff Intrinsic inferInstance intrinsicTopology bundle := by
  have h : @Continuous Diff Intrinsic atlasTopology intrinsicTopology bundle :=
    atlasTests_map (fun g : Intrinsic => (g : M → M)) bundle
  exact (congrArg (fun t => @Continuous Diff Intrinsic t intrinsicTopology bundle)
    radial_eq_atlas).mpr h

theorem bundle_symm_continuous :
    @Continuous Intrinsic Diff intrinsicTopology inferInstance bundle.symm := by
  have h : @Continuous Intrinsic Diff intrinsicTopology atlasTopology bundle.symm :=
    atlasTests_map (fun g : Diff => (g : M → M)) bundle.symm
  exact (congrArg (fun t => @Continuous Intrinsic Diff intrinsicTopology t bundle.symm)
    radial_eq_atlas).mpr h

local instance : TopologicalSpace Intrinsic := intrinsicTopology

def chartHomeomorph : @Homeomorph Diff Intrinsic inferInstance intrinsicTopology where
  toEquiv := bundle
  continuous_toFun := bundle_continuous
  continuous_invFun := bundle_symm_continuous

theorem bundle_tendsto_iff {α : Type} {F : Filter α} {g : α → Intrinsic} {f : Intrinsic} :
    Tendsto g F (@nhds Intrinsic intrinsicTopology f) ↔
      Tendsto (fun a => bundle.symm (g a)) F (𝓝 (bundle.symm f)) := by
  constructor
  · exact fun h => (bundle_symm_continuous.tendsto _).comp h
  · exact fun h => (bundle_continuous.tendsto _).comp h

#print axioms chartHomeomorph
#print axioms bundle_tendsto_iff
end Closing.Charts
