module

public import ClosingVerification.C2Stereo

@[expose] public section
/-! Regularity by radial extension agrees with Mathlib's manifold
regularity for the standard smooth product of spheres. -/
noncomputable section
open Metric Module Set Filter Function Topology
open scoped ContDiff Manifold
namespace Closing.Charts
open Global

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- The boundaryless product model in Mathlib's stereographic atlas. -/
abbrev model := 𝓘(ℝ,E 3).prod 𝓘(ℝ,E 25)

theorem embed_contMDiff : ContMDiff model 𝓘(ℝ,A) ∞ embed := by
  intro x
  apply contMDiffAt_iff_source.mpr
  let c := stereo (-x.1,-x.2)
  have ht : extChartAt model x x ∈ c.target := by rw [stereo_target]; trivial
  exact (c.bwd _ ht).contMDiffAt.contMDiffWithinAt

theorem retract_contMDiffAt (x : M) :
    ContMDiffAt 𝓘(ℝ,A) model ∞ Local.retract (embed x) := by
  rw [contMDiffAt_iff_target,Local.retract_embed]
  let c := stereo (-x.1,-x.2)
  have hx : x ∈ c.source := mem_chart_source (ModelProd (E 3) (E 25)) x
  exact ⟨Local.retract_cont x,(c.fwd _ hx).contMDiffAt⟩

/-- The radial extension and the intrinsic definition have the same
regularity at each point, including at orders 2 and ∞. -/
theorem regularAt_iff_contMDiffAt {n : WithTop ℕ∞} (hn : n ≤ ∞) (g : M → M) (x : M) :
    ContDiffAt ℝ n (radial g) (embed x) ↔ ContMDiffAt model model n g x := by
  constructor
  · intro h
    have hc := h.contMDiffAt.comp x ((embed_contMDiff x).of_le hn)
    have hr : ContMDiffAt 𝓘(ℝ,A) model n Local.retract ((radial g ∘ embed) x) := by
      rw [comp_apply,radial_embed]
      exact (retract_contMDiffAt _).of_le hn
    apply (hr.comp x hc).congr_of_eventuallyEq
    exact Eventually.of_forall fun y => by simp [radial_embed]
  · intro h
    have hg : ContMDiffAt model model n g (Local.retract (embed x)) := by
      rw [Local.retract_embed]; exact h
    have hc := hg.comp (embed x) ((retract_contMDiffAt x).of_le hn)
    exact (((embed_contMDiff ((g ∘ Local.retract) (embed x))).of_le hn).comp
      (embed x) hc).contDiffAt

theorem regular_iff_contMDiff {n : WithTop ℕ∞} (hn : n ≤ ∞) (g : M → M) :
    Regular n g ↔ ContMDiff model model n g :=
  forall_congr' (regularAt_iff_contMDiffAt hn g)

theorem smooth_iff_contMDiff (g : Diff) :
    Smooth g ↔ ContMDiff model model ∞ (g : M → M) ∧
      ContMDiff model model ∞ (g.homeo.symm : M → M) :=
  and_congr (regular_iff_contMDiff le_rfl _) (regular_iff_contMDiff le_rfl _)

/-- The project contains precisely all homeomorphisms of the sphere product
of class C² with C² inverse. -/
theorem admissible_iff_contMDiff (g : M ≃ₜ M) :
    (∃ f : Diff, f.homeo = g) ↔
    ContMDiff model model 2 (g : M → M) ∧ ContMDiff model model 2 (g.symm : M → M) := by
  rw [← regular_iff_contMDiff (by decide), ← regular_iff_contMDiff (by decide)]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨f.forward,f.inverse⟩
  · rintro ⟨hf,hi⟩
    exact ⟨⟨g,hf,hi⟩,rfl⟩

#print axioms regular_iff_contMDiff
#print axioms smooth_iff_contMDiff
#print axioms admissible_iff_contMDiff
end Closing.Charts
