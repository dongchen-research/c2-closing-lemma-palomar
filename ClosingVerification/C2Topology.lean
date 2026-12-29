module

public import ClosingVerification.C2CompactOpen
public import ClosingVerification.C2Recovery
public import ClosingVerification.C2ChartInverse
public import ClosingVerification.C2Manifold

@[expose] public section
/-! Equality of the compact-open chart topology and the radial topology
on the full space of C² diffeomorphisms of S³ × S²⁵. -/
noncomputable section
open Filter Set Function Topology
open scoped ContDiff UniformConvergence
namespace Closing.Charts
open Global Center
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {P : Type} [TopologicalSpace P] {C : Set Chart}

theorem radial_of_continuous (g : P → Diff) (hg : Continuous g) :
    RadialFamily (fun p => (g p : M → M)) := by
  have h : Continuous (fun z : P × M => (g z.1,z.2)) :=
    (hg.comp continuous_fst).prodMk continuous_snd
  exact ⟨fun p => (g p).forward,eval_cont.comp h,jet_cont.comp h⟩

private def record (q : M ≃ₜ M) : C(M,M) × (M →ᵤ Jet) :=
  (⟨q,q.continuous⟩,jets q)

private theorem radial_record (h : P → M ≃ₜ M)
    (hr : RadialFamily (fun p => (h p : M → M))) :
    Continuous (fun p => record (h p)) := by
  have hv : Continuous (fun p => (⟨h p,(h p).continuous⟩ : C(M,M))) :=
    ContinuousMap.continuous_of_continuous_uncurry _ hr.val
  exact hv.prodMk (continuous_uniform_of_joint
    (fun p => UniformFun.toFun (jets (h p))) hr.jets)

/-- Control in charts of the forward maps alone suffices for control
of both parts of the radial profile, including the 2 inverse derivatives. -/
theorem continuous_of_charts (g : P → Diff) (hc : Covers C)
    (hg : InCharts C (fun p => (g p : M → M))) : Continuous g := by
  have hf := hg.radialFamily hc
  have hi := (inverse_inCharts g hg hf.val).radialFamily hc
  apply (continuous_induced_rng (f := profile) (g := g)).mpr
  exact (radial_record (fun p => (g p).homeo) hf).prodMk
    (radial_record (fun p => (g p).homeo.symm) hi)

/-- The statement holds for any covering by smooth coordinate charts. -/
theorem continuous_iff_charts (g : P → Diff) (hc : Covers C) :
    Continuous g ↔ @Continuous P Diff _ (topologyOf C) g := by
  rw [continuous_topologyOf_iff]
  exact ⟨fun hg => (radial_of_continuous g hg).inCharts C,continuous_of_charts g hc⟩

theorem radial_eq_of_cover (hc : Covers C) :
    (inferInstance : TopologicalSpace Diff) = topologyOf C := by
  apply le_antisymm
  · exact continuous_id_iff_le.mp ((continuous_iff_charts (P := Diff) id hc).mp continuous_id)
  · have h := @continuous_iff_charts Diff (topologyOf C) C id hc
    exact continuous_id_iff_le.mp (h.mpr (@continuous_id Diff (topologyOf C)))

theorem standard_cover : Covers (range stereo) := by
  intro x
  obtain ⟨p,hp⟩ := stereo_cover x
  exact ⟨_,⟨p,rfl⟩,hp⟩

/-- The ordinary C² topology, using the product stereographic atlas. -/
@[instance_reducible] def chartTopology : TopologicalSpace Diff :=
  topologyOf (range stereo)

theorem radial_eq_chart :
    (inferInstance : TopologicalSpace Diff) = chartTopology :=
  radial_eq_of_cover standard_cover

theorem profile_eq_chart :
    TopologicalSpace.induced profile inferInstance = chartTopology := radial_eq_chart

theorem all_charts_eq : topologyOf Set.univ = chartTopology := by
  have hc : Covers Set.univ := by
    intro x
    obtain ⟨p,hp⟩ := stereo_cover x
    exact ⟨_,mem_univ _,hp⟩
  exact (radial_eq_of_cover hc).symm.trans radial_eq_chart

#print axioms radial_eq_chart
#print axioms all_charts_eq
end Closing.Charts
