module

public import ClosingVerification.DataBoundary
public import ClosingVerification.PerturbRowsReady

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

noncomputable section
open Filter Set Topology Function Metric
open scoped NNReal
namespace Closing.Fold.Perturb
open Angular Local Local.Escape Local.Escape.FilterData Mixed Center Global StripPeriodic Local.Split
open Nominal Nominal.Rows StripObserved StripDomain StripDomain.Functions Filtration Carry
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 110000
set_option backward.isDefEq.respectTransparency false

variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    {e : Extension a p C} {g : Global.Diff} {c : Verified a p C}
    {z : Plan a} {S : ClockSeed a p} {P Q : Global.Diff → ℝ}
    {B M W T D ω η γ A L κ ε : ℝ} {ν : ℝ≥0}


theorem supply (d : Switch.Data Δ) (hb : 0 < b) (hb' : b ≤ 1/100000)
    (R δ : ℝ) (K : Set Concrete.V) : Supply d b R δ K := by
  apply supply_of_ready hb hb'
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1/2 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [hs,self_mem_nhdsWithin] with s hs' hsp W ξ hw hξ
  have hpos : 0 < s := hsp
  let B := StripDomain.inputBound s W
  have hB : Sizes s W B := sizes s W hw
  let N := need B
  have hb₀ := zero_le_one.trans hB.one
  have hN : 1 ≤ N := by unfold N need; nlinarith
  have hh : 0 < margin W := (by norm_num : (0:ℝ) < 2).trans_le
    ((positive_cost hw).trans (positive_margin hw))
  let ω := min (1/4) (ξ/(4*margin W))
  have hω : 0 < ω := by unfold ω; positivity
  have hω' : 4*ω ≤ 1 := by linarith only [show ω ≤ 1/4 from min_le_left _ _]
  have hε : 4*ω*margin W ≤ ξ := by
    have hw' : ω ≤ ξ/(4*margin W) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 4*margin W)).mp hw']
  refine ⟨N,16*N,ω,4*ω,hN,by linarith,hω,by positivity,?_⟩
  have hd : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ * Functions.drift B ≤ ω :=
    ((show Continuous (fun κ : ℝ => κ * Functions.drift B) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by simpa using hω))).filter_mono nhdsWithin_le_nhds
  have ht : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [ht,hd] with κ hκ' hd' _ hκ σ l _ m u C S P Q z hk hv ht ha c E g γ A L T ν h
  obtain ⟨H⟩ := h.passage
  subst κ
  exact supplied_of_boundary H h.rates hpos hs' hw hB le_rfl le_rfl hω' hε hκ hκ' hd'
    hv ht ha ⟨h.origin,h.both,h.full,h.aux⟩ h.atLevel

#print axioms supply
end Closing.Fold.Perturb
