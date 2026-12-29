module

public import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public section
/-! Compact-open tests with a varying open domain. A test requires the
whole compact set to be in the domain and its image to lie in an open set.
For a family the equivalent condition is joint continuity where defined,
with the domain open in parameter times space. -/
noncomputable section
open Filter Set Topology
open scoped UniformConvergence

namespace Closing.Charts
variable {P S I X Y : Type} [TopologicalSpace P] [TopologicalSpace X]

section Tests
variable [TopologicalSpace Y]

@[instance_reducible] def tests (D : I → S → Set X) (J : I → S → X → Y) : TopologicalSpace S :=
  TopologicalSpace.generateFrom {U | ∃ (i : I) (K : Set X) (W : Set Y),
    IsCompact K ∧ IsOpen W ∧ U = {s | K ⊆ D i s ∧ MapsTo (J i s) K W}}

theorem continuous_tests_iff [LocallyCompactSpace X]
    (D : I → S → Set X) (J : I → S → X → Y) (g : P → S)
    (ho : ∀ i s, IsOpen (D i s)) (hc : ∀ i s x, x ∈ D i s → ContinuousAt (J i s) x) :
    @Continuous P S _ (tests D J) g ↔
      ∀ i (b : P × X), b.2 ∈ D i (g b.1) →
        (∀ᶠ z : P × X in 𝓝 b, z.2 ∈ D i (g z.1)) ∧
        ContinuousAt (fun z : P × X => J i (g z.1) z.2) b := by
  unfold tests
  rw [continuous_generateFrom_iff]
  constructor
  · intro hg i b hb
    have hnear (W : Set Y) (hW : IsOpen W) (hw : J i (g b.1) b.2 ∈ W) :
        ∀ᶠ z : P × X in 𝓝 b, z.2 ∈ D i (g z.1) ∧ J i (g z.1) z.2 ∈ W := by
      have hd : D i (g b.1) ∈ 𝓝 b.2 := (ho i _).mem_nhds hb
      have hJ : (J i (g b.1)) ⁻¹' W ∈ 𝓝 b.2 := hc i _ _ hb (hW.mem_nhds hw)
      obtain ⟨K,hK,hsub,hcK⟩ := local_compact_nhds (inter_mem hd hJ)
      let U := {s | K ⊆ D i s ∧ MapsTo (J i s) K W}
      have hU : IsOpen (g ⁻¹' U) := hg U ⟨i,K,W,hcK,hW,rfl⟩
      have hu : b.1 ∈ g ⁻¹' U := ⟨fun _ h => (hsub h).1,fun _ h => (hsub h).2⟩
      refine Filter.eventually_of_mem (prod_mem_nhds (hU.mem_nhds hu) hK) ?_
      rintro ⟨p,x⟩ ⟨hp,hx⟩
      exact ⟨hp.1 hx,hp.2 hx⟩
    refine ⟨(hnear univ isOpen_univ (mem_univ _)).mono (fun _ h => h.1),?_⟩
    intro T hT
    obtain ⟨W,hWT,hW,hw⟩ := mem_nhds_iff.mp hT
    exact (hnear W hW hw).mono (fun _ h => hWT h.2)
  · rintro hall _ ⟨i,K,W,hK,hW,rfl⟩
    let O := {z : P × X | z.2 ∈ D i (g z.1) ∧ J i (g z.1) z.2 ∈ W}
    have ho' : IsOpen O := by
      apply isOpen_iff_mem_nhds.mpr
      intro b hb
      obtain ⟨hd,hj⟩ := hall i b hb.1
      exact inter_mem hd (hj (hW.mem_nhds hb.2))
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hs : ({p} : Set P) ×ˢ K ⊆ O := by
      rintro ⟨q,x⟩ ⟨hq,hx⟩
      obtain rfl : q = p := hq
      exact ⟨hp.1 hx,hp.2 hx⟩
    obtain ⟨U,V,hu,_,hpu,hkv,huv⟩ := generalized_tube_lemma isCompact_singleton hK ho' hs
    refine mem_of_superset (hu.mem_nhds (hpu (mem_singleton p))) ?_
    intro q hq
    exact ⟨fun x hx => (huv (mk_mem_prod hq (hkv hx))).1,
           fun x hx => (huv (mk_mem_prod hq (hkv hx))).2⟩
end Tests

theorem continuous_uniform_of_joint [CompactSpace X] [UniformSpace Y]
    (h : P → X → Y) (hh : Continuous (Function.uncurry h)) :
    Continuous (fun p => UniformFun.ofFun (h p)) := by
  let F : C(P × X,Y) := ⟨Function.uncurry h,hh⟩
  exact (ContinuousMap.continuous_iff_continuous_uniformFun F.curry).mp F.curry.continuous

#print axioms continuous_tests_iff
#print axioms continuous_uniform_of_joint
end Closing.Charts
