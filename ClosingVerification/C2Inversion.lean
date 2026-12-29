module

public import ClosingVerification.CenterJoint
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section
/-!
Joint continuity of the derivatives of a family of local inverses.
The independent variable is in a real Banach space. The family parameter
is only topological. We assume continuity of the inverse values and
deduce continuity of the first 2 derivatives from the forward jets.
-/
noncomputable section
open Filter Function Topology
namespace Closing.Charts
open Center
set_option maxHeartbeats 1200000
variable {P E : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem right_prod {f g : E → E} {x : E}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x)
    (hr : f ∘ g =ᶠ[𝓝 x] id) :
    fderiv ℝ f (g x) * fderiv ℝ g x = 1 := by
  change (fderiv ℝ f (g x)).comp (fderiv ℝ g x) = _
  rw [← fderiv_comp x (first_diff hf) (first_diff hg),hr.fderiv_eq, fderiv_id]
  rfl

open ContinuousLinearMap in
private theorem second_inverse {f g : E → E} {x : E}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x)
    (hr : f ∘ g =ᶠ[𝓝 x] id) (hl : fderiv ℝ g x * fderiv ℝ f (g x) = 1) :
    let W := fderiv ℝ g x
    let D := fderiv ℝ (fderiv ℝ f) (g x);
    -((compL ℝ E E E W).comp (((compL ℝ E E E).flip W).comp (D.comp W))) =
      fderiv ℝ (fderiv ℝ g) x := by
  intro W D
  have he : fderiv ℝ (fderiv ℝ (f ∘ g)) x = 0 := by
    rw [(hr.fderiv (𝕜 := ℝ)).fderiv_eq]
    have hid : fderiv ℝ (id : E → E) = fun _ : E => ContinuousLinearMap.id ℝ E :=
      funext fun _ => fderiv_id
    rw [hid,fderiv_const_apply]
  rw [second_comp hg hf] at he
  ext v w
  have h := congrArg (fun T : E →L[ℝ] E →L[ℝ] E => W (T v w)) he
  change W (fderiv ℝ f (g x) ((fderiv ℝ (fderiv ℝ g) x) v w) +
      D (W v) (W w)) = W 0 at h
  rw [map_add,map_zero] at h
  have hi (u : E) : W (fderiv ℝ f (g x) u) = u :=
    congrArg (fun J : E →L[ℝ] E => J u) hl
  rw [hi] at h
  change -(W (D (W v) (W w))) = _
  exact neg_eq_of_add_eq_zero_left h

variable [CompleteSpace E]

private theorem inverse_cont {X : Type} [TopologicalSpace X]
    {U V : X → E →L[ℝ] E} {x : X}
    (hc : ContinuousAt U x)
    (hr : ∀ᶠ z in 𝓝 x, U z * V z = 1) (hl : V x * U x = 1) :
    ContinuousAt V x ∧ ∀ᶠ z in 𝓝 x, V z * U z = 1 := by
  let a : (E →L[ℝ] E)ˣ := ⟨U x,V x,hr.self_of_nhds,hl⟩
  have hu : ∀ᶠ z in 𝓝 x, IsUnit (U z) :=
    hc.preimage_mem_nhds (Units.isOpen.mem_nhds a.isUnit)
  have hi : ContinuousAt Ring.inverse (U x) := NormedRing.inverse_continuousAt a
  have he : ∀ᶠ z in 𝓝 x, Ring.inverse (U z) = V z := by
    filter_upwards [hu,hr] with z hz hz'
    have h := Ring.inverse_mul_cancel_left (U z) (V z) hz
    rwa [hz',mul_one] at h
  refine ⟨(hi.comp hc).congr he,?_⟩
  filter_upwards [hu,he] with z hz hz'
  rw [← hz']
  exact Ring.inverse_mul_cancel _ hz

open ContinuousLinearMap in
theorem joint_inverse {f g : P → E → E} {b : P × E}
    (hf : Joint f (b.1, g b.1 b.2))
    (hg : ∀ᶠ z : P × E in 𝓝 b, ContDiffAt ℝ 2 (g z.1) z.2)
    (hv : ContinuousAt (fun z : P × E => g z.1 z.2) b)
    (hr : ∀ᶠ z : P × E in 𝓝 b, f z.1 ∘ g z.1 =ᶠ[𝓝 z.2] id)
    (hl : g b.1 ∘ f b.1 =ᶠ[𝓝 (g b.1 b.2)] id) : Joint g b := by
  let Y (z : P × E) := (z.1,g z.1 z.2)
  let U (z : P × E) := fderiv ℝ (f z.1) (g z.1 z.2)
  let V (z : P × E) := fderiv ℝ (g z.1) z.2
  let D (z : P × E) := fderiv ℝ (fderiv ℝ (f z.1)) (g z.1 z.2)
  have hy : ContinuousAt Y b := continuousAt_fst.prodMk_nhds hv
  have hu : ContinuousAt U b := hf.first.comp (f := Y) hy
  have hd : ContinuousAt D b := hf.second.comp (f := Y) hy
  have hs : ∀ᶠ z in 𝓝 b, ContDiffAt ℝ 2 (f z.1) (g z.1 z.2) := hy.eventually hf.smooth
  have hr' : ∀ᶠ z in 𝓝 b, U z * V z = 1 := by
    filter_upwards [hs,hg,hr] with z hz hz' hz''
    exact right_prod hz hz' hz''
  have hl' : V b * U b = 1 := by
    have he : f b.1 (g b.1 b.2) = b.2 := hr.self_of_nhds.eq_of_nhds
    have h' : ContDiffAt ℝ 2 (g b.1) (f b.1 (g b.1 b.2)) := he.symm ▸ hg.self_of_nhds
    have h := right_prod h' hs.self_of_nhds hl
    rw [he] at h
    exact h
  obtain ⟨hw,hl''⟩ := inverse_cont hu hr' hl'
  refine ⟨hg,hv,hw,?_⟩
  have h₁ := (compL ℝ E E E).continuous.continuousAt.comp hw
  have h₂ := (compL ℝ E E E).flip.continuous.continuousAt.comp hw
  apply (h₁.clm_comp (h₂.clm_comp (hd.clm_comp hw))).neg.congr
  filter_upwards [hs,hg,hr,hl''] with z h₁ h₂ h₃ h₄
  exact second_inverse h₁ h₂ h₃ h₄

#print axioms joint_inverse
end Closing.Charts
