module

public import ClosingVerification.C2Inversion
public import ClosingVerification.C2Coordinates

@[expose] public section
/-!
On the compact product of spheres, joint continuity of the forward values
implies joint continuity of the inverse values. In local coordinates this
allows the 2 derivatives of the inverse to be recovered from forward jets.
-/
noncomputable section
open Filter Function Topology Set
namespace Closing.Charts
open Center Global
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {P : Type} [TopologicalSpace P] {C : Set Chart}

/-- Projection along the compact factor sends the closed graph over a
closed set to the inverse image of that set under the inverse family. -/
theorem inverse_values (g : P → Global.Diff)
    (hc : Continuous (fun z : P × M => g z.1 z.2)) :
    Continuous (fun z : P × M => (g z.1).homeo.symm z.2) := by
  apply continuous_iff_isClosed.mpr
  intro K hK
  let S := {z : (P × M) × M | z.2 ∈ K ∧ (g z.1.1).homeo z.2 = z.1.2}
  have hu : Continuous (fun z : (P × M) × M => (g z.1.1).homeo z.2) :=
    hc.comp (f := fun z : (P × M) × M => (z.1.1,z.2)) (continuous_fst.fst.prodMk continuous_snd)
  have hs : IsClosed S :=
    (hK.preimage continuous_snd).inter (isClosed_eq hu continuous_fst.snd)
  have he : (fun z : P × M => (g z.1).homeo.symm z.2) ⁻¹' K = Prod.fst '' S := by
    ext z
    constructor
    · intro hz
      exact ⟨(z,(g z.1).homeo.symm z.2),⟨hz,(g z.1).homeo.apply_symm_apply _⟩,rfl⟩
    · rintro ⟨⟨z,y⟩,⟨hy,he⟩,rfl⟩
      change (g z.1).homeo y = z.2 at he
      change (g z.1).homeo.symm z.2 ∈ K
      rw [←he,(g z.1).homeo.symm_apply_apply]
      exact hy
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hs

private theorem reverse_domain {c d : Chart} (q : M ≃ₜ M) {x : X}
    (hx : x ∈ domain c d q) :
    coord c d q x ∈ domain d c q.symm := by
  refine ⟨d.map_source hx.2,?_⟩
  change q.symm (d.symm (d.toOpenPartialHomeomorph (q (c.symm x)))) ∈ c.source
  rw [d.left_inv hx.2, q.symm_apply_apply]
  exact c.map_target hx.1

private theorem local_inverse {c d : Chart} (q : M ≃ₜ M) {x : X}
    (hx : x ∈ domain c d q) :
    coord d c q.symm ∘ coord c d q =ᶠ[𝓝 x] id := by
  filter_upwards [(open_domain c d q.continuous).eventually_mem hx] with y hy
  change c.toOpenPartialHomeomorph (q.symm (d.symm
    (d.toOpenPartialHomeomorph (q (c.symm y))))) = y
  rw [d.left_inv hy.2,q.symm_apply_apply,c.right_inv hy.1]

theorem inverse_inCharts (g : P → Global.Diff)
    (h : InCharts C (fun p => (g p : M → M)))
    (hc : Continuous (fun z : P × M => g z.1 z.2)) :
    InCharts C (fun p => ((g p).homeo.symm : M → M)) := by
  have hi := inverse_values g hc
  intro c hc' d hd b hb
  have hnear := domain_near (h := fun p => ((g p).homeo.symm : M → M)) hi hb
  have hrev := reverse_domain (g b.1).homeo.symm hb
  have hf := (h d hd c hc' (b.1,coord c d (g b.1).homeo.symm b.2) hrev).2
  refine ⟨hnear, joint_inverse (f := fun p => coord d c (g p)) hf ?_ ?_ ?_ ?_⟩
  · filter_upwards [hnear] with z hz
    exact coord_smooth (g z.1).inverse hz (by decide)
  · have hv : ContinuousAt (fun z : P × X => (z.1,c.symm z.2)) b :=
      continuousAt_fst.prodMk_nhds ((c.continuousAt_symm hb.1).comp continuousAt_snd)
    exact (d.continuousAt hb.2).comp (f := fun z : P × X => (g z.1).homeo.symm (c.symm z.2)) (hi.continuousAt.comp hv)
  · filter_upwards [hnear] with z hz
    exact local_inverse (g z.1).homeo.symm hz
  · exact local_inverse (g b.1).homeo hrev

#print axioms inverse_values
#print axioms inverse_inCharts
end Closing.Charts
