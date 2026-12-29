module

public import ClosingVerification.NormJet
public import ClosingVerification.RegularFamily

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]
noncomputable section
open Filter Set Topology Function Metric
namespace Closing.StripDomain
open LinkRound
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Type} [TopologicalSpace P] {p : P} {u : P → E → F} {ε : ℝ}

theorem small_on_compact (hu : Saddle.RegularAt p u) (h0 : u p = 0)
    (hε : 0 < ε) {K : Set E} (hK : IsCompact K) :
    ∀ᶠ q in 𝓝 p, ∀ y ∈ K, NormJet (u q) y ε := by
  apply hK.eventually_forall_of_forall_eventually
  intro x _
  have hj := hu x
  have hz : NormJet (u p) x 0 := by
    rw [h0]; exact NormJet.zero x le_rfl
  have hv : ∀ᶠ z : P × E in 𝓝 (p,x), ‖u z.1 z.2‖ < ε :=
    hj.value.norm.eventually (gt_mem_nhds (hz.value.trans_lt hε))
  have hd : ∀ᶠ z : P × E in 𝓝 (p,x), ‖fderiv ℝ (u z.1) z.2‖ < ε :=
    hj.first.norm.eventually (gt_mem_nhds (hz.first.trans_lt hε))
  have h₂ : ∀ᶠ z : P × E in 𝓝 (p,x), ‖second (u z.1) z.2‖ < ε :=
    by
      let H := E →L[ℝ] E →L[ℝ] F
      have ht : ContinuousAt (fun z : P × E => second (u z.1) z.2) (p,x) := hj.second
      have hv : ContinuousAt (fun z : P × E => ‖second (u z.1) z.2‖) (p,x) :=
        (@continuous_norm (E →L[ℝ] E →L[ℝ] F) _).continuousAt.comp ht
      exact hv.eventually (gt_mem_nhds (hz.second.trans_lt hε))
  filter_upwards [hj.smooth,hv,hd,h₂] with z h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂.le,h₃.le,h₄.le⟩

theorem small_difference (hu : Saddle.RegularAt p u)
    (hε : 0 < ε) {K : Set E} (hK : IsCompact K) :
    ∀ᶠ q in 𝓝 p, ∀ y ∈ K, NormJet (u q-u p) y ε := by
  have hf : ContDiff ℝ 2 (u p) := contDiff_iff_contDiffAt.mpr
    (fun x => (hu x).smooth.self_of_nhds)
  exact small_on_compact (hu.sub (Saddle.RegularAt.const hf))
    (by funext x; exact sub_self _) hε hK

#print axioms small_difference
end Closing.StripDomain
