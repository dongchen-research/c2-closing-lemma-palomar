module

public import ClosingVerification.RoundInduction
public import ClosingVerification.MainClock

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Reduction to the actual one-round step with common frames. -/
noncomputable section
open Filter Topology Set
namespace Closing.Fold
open Local Global Filtration Nominal Nominal.Rows
set_option maxHeartbeats 1400000

variable {Δ b R s σ l δ t A : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Family d b R s σ l δ K)

def RoundInputs (d : Switch.Data Δ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < 1/100 ∧
    ∀ᶠ R : ℝ in atTop, ∀ K : Set Concrete.V, IsCompact K →
    ∀ δ : ℝ, Tolerance (equations d) K δ →
    ∀ᶠ A : ℝ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0,
    ∃ l ∈ Ioo 0 σ, ∀ (a : Family d b R s σ l δ K) (p : Rect s)
      (C : Mixed.Frame (Mixed.nominal a p)) (z : ClockSeed a p) (P Q : Global.Diff → ℝ),
      (∃ t, 0 < t ∧ StripPeriodic.Values a p C z P Q t) → Rounds a p C z P Q A

theorem nearby_of_rounds (h : RoundInputs d) : NearbyInputs d := by
  intro t ht
  obtain ⟨b,hb,hb',hr⟩ := h
  refine ⟨b,hb,hb',?_⟩
  filter_upwards [hr] with R hR K hK δ hδ
  filter_upwards [hR K hK δ hδ] with A hA
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1/32 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32))
  filter_upwards [hA,StripPeriodic.uniform_values d hb hb' ht R δ K,hs] with s h₁ h₂ h₃
  filter_upwards [h₁,h₂] with σ hr' hv
  obtain ⟨l,hl,h⟩ := hr'
  refine ⟨l,hl,?_⟩
  intro a p
  obtain ⟨C,z,P,Q,v⟩ := hv l hl a p
  exact ⟨C,bounds_of_rounds h₃.le v (h a p C z P Q ⟨t,ht,v⟩)⟩

end Closing.Fold
