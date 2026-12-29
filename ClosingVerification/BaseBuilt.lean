module

public import ClosingVerification.BaseRows

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! A compactly supported smooth base inverse with the full transition
table on open neighborhoods. The support and collars use only the rates. -/
noncomputable section
open scoped ContDiff Manifold
open Filter Topology Set
namespace Closing.Fold
open Local Speed
variable {r : Rates} {f : ℝ → ℝ} {H : Base ≃ₘ[ℝ] Base}

theorem core_strip (h : Small r) (i : Fin 4) : core r i ⊆ box.strip (target i) :=
  fun _ hp => ⟨band_strip i (band_sub h i hp.1),hp.2⟩

def Formula (r : Rates) (i : Fin 4) (p : Base) :=
  pack3 (rows r (p 0) (p 1) (p 2) i)

theorem near_rows (h : Small r) (hf : Schedule r.b r.σ f) {U : Set Base}
    (hu : IsOpen U) (hd : box.D ⊆ U)
    (he : ∀ p ∈ U, H p = pack3 (mapping r f (unpack3 p))) (i : Fin 4) (p : Base)
    (hp : p ∈ core r i) : H =ᶠ[𝓝 p] Formula r i := by
  have hc : Continuous (fun x : Base => x 0) := by fun_prop
  have hv : Continuous (fun x : Base => |v r (x 0) (x 1) (x 2)|) := by unfold v; fun_prop
  have hv' : ∀ᶠ q : Base in 𝓝 p, |v r (q 0) (q 1) (q 2)| < 1/10 :=
    hv.continuousAt.eventually (gt_mem_nhds (strict_v h (p 0) hp.2.1 hp.2.2))
  filter_upwards [hu.mem_nhds (hd (strip_sub _ (core_strip h i hp))),
    hc.continuousAt ((safe_open r i).mem_nhds (safe_sub h i hp.1)),
    hc.continuousAt.eventually (hf.exact_on i _ hp.1),hv'] with q hq hs ha hl
  rw [he q hq]
  exact congrArg pack3 (compute i hs ha hl.le)

structure Built (r : Rates) (H : Base ≃ₘ[ℝ] Base) (C : Fin 4 → Collar) : Prop where
  support : BaseSupport H
  traps : Escape.BaseConditions box H C
  separated : ∀ i j, i ≠ j → Disjoint (C i).U (C j).U
  dom : ∀ i, (C i).K = H '' core r i
  equations : ∀ i p, p ∈ core r i → H =ᶠ[𝓝 p] Formula r i

theorem base_exists (h : Small r) : ∃ H C, Built r H C := by
  obtain ⟨U,hu,hd,_,hk⟩ := exists_open_between_and_isCompact_closure box.Dcomp isOpen_univ (subset_univ _)
  obtain ⟨H,f,hH,hf,he⟩ := build h hk
  have hu' := fun p hp => he p (subset_closure (s := U) hp)
  exact ⟨H,collar h H,hH,conditions h hf (fun p hp => hu' p (hd hp)),disjoint h H,
    fun _ => rfl,near_rows h hf hu hd hu'⟩

end Closing.Fold
