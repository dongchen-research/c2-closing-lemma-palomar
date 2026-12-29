module

public import ClosingVerification.C2Topology
public import ClosingVerification.C2UniformTests

@[expose] public section
/-! The standard C² topology and convergence criterion, stated directly
using Mathlib's atlas. The tests below use only the forward map in charts. -/
noncomputable section
open Filter Set Function Topology
open scoped ContDiff Manifold
namespace Closing.Charts
open Global
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- Charts from Mathlib's charted space instance on the sphere product. -/
def standardCharts : Set (OpenPartialHomeomorph M X) :=
  atlas (ModelProd (E 3) (E 25)) M

theorem standardCharts_eq :
    standardCharts = range (fun p : M => (stereo p).toOpenPartialHomeomorph) :=
  stereo_atlas

def overlap (c d : OpenPartialHomeomorph M X) (f : M → M) :=
  {z | z ∈ c.target ∧ f (c.symm z) ∈ d.source}

def localJet (c d : OpenPartialHomeomorph M X) (f : M → M) : X → LocalJet :=
  jet (d ∘ f ∘ c.symm)

/-- For a family of maps, the usual compact-open topology of their
coordinate expressions and derivatives up to order 2. -/
@[instance_reducible] def atlasTests {S : Type} (u : S → M → M) : TopologicalSpace S :=
  tests (fun (i : standardCharts × standardCharts) s => overlap i.1.val i.2.val (u s))
    (fun i s => localJet i.1.val i.2.val (u s))

@[instance_reducible] def atlasTopology : TopologicalSpace Diff :=
  atlasTests (fun g : Diff => (g : M → M))

theorem chart_eq_atlas : chartTopology = atlasTopology := by
  unfold atlasTopology atlasTests chartTopology topologyOf tests
  congr 1
  ext U
  constructor
  · rintro ⟨⟨⟨c,⟨p,rfl⟩⟩,⟨d,⟨q,rfl⟩⟩⟩,K,W,hK,hW,hU⟩
    have hmem (a : M) : (stereo a).toOpenPartialHomeomorph ∈ standardCharts :=
      standardCharts_eq.symm ▸ mem_range_self a
    exact ⟨(⟨_,hmem p⟩,⟨_,hmem q⟩),K,W,hK,hW,hU⟩
  · rintro ⟨⟨⟨c,hc⟩,⟨d,hd⟩⟩,K,W,hK,hW,hU⟩
    rw [standardCharts_eq] at hc hd
    obtain ⟨p,rfl⟩ := hc
    obtain ⟨q,rfl⟩ := hd
    exact ⟨(⟨stereo p,mem_range_self _⟩,⟨stereo q,mem_range_self _⟩),K,W,hK,hW,hU⟩

/-- Equality of topologies on the entire diffeomorphism space. -/
theorem radial_eq_atlas :
    TopologicalSpace.induced profile inferInstance = atlasTopology :=
  profile_eq_chart.trans chart_eq_atlas

variable {α : Type} {F : Filter α} {g : α → Diff} {f : Diff}

theorem tendsto_of_cover_iff {C : Set Chart} (hc : Covers C) :
    Tendsto g F (𝓝 f) ↔ ∀ c ∈ C, ∀ d ∈ C, ∀ K : Set X,
      IsCompact K → K ⊆ domain c d f →
        (∀ᶠ a in F, K ⊆ domain c d (g a)) ∧
        TendstoUniformlyOn (fun a => jet (coord c d (g a))) (jet (coord c d f)) F K := by
  have he : 𝓝 f = @nhds Diff (topologyOf C) f :=
    congrArg (fun t => @nhds Diff t f) (radial_eq_of_cover hc)
  rw [he]
  unfold topologyOf
  rw [tendsto_tests_iff (chartDomain (C := C)) chartJet
    (fun i s => open_domain i.1.val i.2.val (g := (s : M → M)) s.homeo.continuous) chartJet_cont]
  constructor
  · exact fun h c h₁ d h₂ => h (⟨c,h₁⟩,⟨d,h₂⟩)
  · rintro h ⟨⟨c,h₁⟩,⟨d,h₂⟩⟩
    exact h c h₁ d h₂

/-- For a net, the coordinate expressions must eventually be defined on K.
Their values and first 2 derivatives then converge uniformly there. -/
theorem tendsto_iff_uniform_on_compacts :
    Tendsto g F (𝓝 f) ↔ ∀ c ∈ standardCharts, ∀ d ∈ standardCharts, ∀ K : Set X,
      IsCompact K → K ⊆ overlap c d f →
        (∀ᶠ a in F, K ⊆ overlap c d (g a)) ∧
        TendstoUniformlyOn (fun a => localJet c d (g a)) (localJet c d f) F K := by
  rw [tendsto_of_cover_iff standard_cover,standardCharts_eq]
  constructor
  · rintro h _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    exact h _ (mem_range_self p) _ (mem_range_self q)
  · rintro h _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    exact h _ (mem_range_self p) _ (mem_range_self q)

#print axioms radial_eq_atlas
#print axioms tendsto_iff_uniform_on_compacts
end Closing.Charts
