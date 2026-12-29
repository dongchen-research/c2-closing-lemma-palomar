module

public import ClosingVerification.GlobalRemaining
public import ClosingVerification.NominalJoin
public import ClosingVerification.StripStep
public import ClosingVerification.StrictArrow
public import ClosingVerification.FiveGraphs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A sufficient local hypothesis for Theorem 1.1. Individual cell equations,
pointwise strip estimates and the frame replace the joined nominal paths
and normalized periodic-orbit estimates. -/
noncomputable section
set_option maxHeartbeats 1800000
open Filter Set Topology
namespace Closing.Fold
open Local Global Filtration
variable {Δ b R s σ l δ ε A₀ B : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Family d b R s σ l δ K)

structure OrbitReadings (p : Rect s) (A₀ ε : ℝ) {C : Mixed.Frame (Mixed.nominal a p)} (c : Mixed.Verified a p C) where
  β : Global.Diff → ℝ
  θ : Global.Diff → ℝ
  ratio : Global.Diff → ℝ
  nominal : β (Mixed.nominal a p) = b ∧ θ (Mixed.nominal a p) = Local.phase ∧
    ratio (Mixed.nominal a p) = 1
  varies : ContinuousAt β (Mixed.nominal a p) ∧ ContinuousAt θ (Mixed.nominal a p) ∧
    ContinuousAt ratio (Mixed.nominal a p)
  bounds : ∀ᶠ g : Global.Diff in 𝓝 (Mixed.nominal a p), ∀ x ∈ (a.member p).regions.O, ∀ vs,
    OrbitList (g : Global.M → Global.M) (a.member p).regions x vs →
    ∃ w, StripStep.RawLocal d A₀ s ε (c.recentered.seed (s^4) β θ ratio g) vs w


def UniformSamples (d : Switch.Data Δ) (b A₀ B ε s : ℝ) : Prop :=
  ∀ᶠ u in 𝓝 (Switch.base b Local.phase), ∀ vs w,
    StripStep.RawLocal d A₀ s ε u vs w → Sampled d s A₀ B ε u vs

theorem observe_of_readings {p : Rect s} {C : Mixed.Frame (Mixed.nominal a p)}
    {c : Mixed.Verified a p C} (h : OrbitReadings a p A₀ ε c)
    (hu : UniformSamples d b A₀ B ε s) : Nonempty (Observations a p A₀ B ε c) := by
  refine ⟨⟨h.β,h.θ,h.ratio,h.nominal,h.varies,?_⟩⟩
  have ht : Tendsto (c.recentered.seed (s^4) h.β h.θ h.ratio) (𝓝 (Mixed.nominal a p))
      (𝓝 (Switch.base b Local.phase)) := by
    have hv := (c.recentered.seed_cont (s^4) h.β h.θ h.ratio h.varies.1
      h.varies.2.1 h.varies.2.2).tendsto
    have hz := c.recentered.seed_zero (s^4) h.β h.θ h.ratio h.nominal.2.2
    rw [h.nominal.1,h.nominal.2.1] at hz
    rw [hz] at hv
    exact hv
  filter_upwards [h.bounds, ht.eventually hu] with g hg hu' x hx vs hv
  obtain ⟨w,hw⟩ := hg x hx vs hv
  exact hu' vs w hw

structure LocalEstimates (A₀ ε : ℝ) where
  scalar : Tuning.Sequence
  ok : ℕ → Tuning.Point → Prop
  mark : ∀ p ∈ Tuning.parameterBox (s^10),
    scalar 0 p = firstDisplacement (s^4) p ∧ ok 0 p
  cont : ∀ n, ContinuousOn (Tuning.pairs scalar n)
    (Tuning.admissible (s^4) (s^10) scalar ok n)
  localStep : ∀ n, ∀ p ∈ Tuning.admissible (s^4) (s^10) scalar ok (n+1),
    (∀ x ∈ Tuning.intervals (s^4), ∃ (j : Cells) (P : Tuning.Passages) (η : ℝ),
      j.Certified (s^4) (s^10) η (scalar n p) P x ∧
      scalar (n+1) p =ᶠ[𝓝 x] j.next (s^4)) ∧ ok (n+1) p
  limits : ∀ p : Rect s, (∀ n, Tuning.pairs scalar n p.val ∈ Tuning.parameterBox (s^10) ∧
    Tuning.Tangent (s^4) (s^10) (scalar n p.val) ∧ ok n p.val) →
    Nonempty (a.CellSystem p) ∧ ∃ C : Mixed.Frame (Mixed.nominal a p),
      ∀ c : Mixed.Verified a p C, Nonempty (OrbitReadings a p A₀ ε c)


theorem local_estimates (hR : SwitchBound d R) (hu : UniformSamples d b A₀ B ε s)
    (h : LocalEstimates a A₀ ε) : Nonempty (Estimates a A₀ B ε) := by
  refine ⟨⟨h.scalar,h.ok,h.mark,h.cont,h.localStep,?_⟩⟩
  intro p hp
  obtain ⟨⟨m⟩,C,hy⟩ := h.limits p hp
  refine ⟨⟨m.matchesOfCells hR⟩,C,fun c => ?_⟩
  obtain ⟨o⟩ := hy c
  exact observe_of_readings a o hu

def LocalInputs (d : Switch.Data Δ) (ε : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < 1/100 ∧
    ∀ᶠ R : ℝ in atTop, ∀ K : Set Concrete.V, IsCompact K →
    ∀ δ : ℝ, Tolerance (equations d) K δ →
    ∀ᶠ A₀ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0,
    ∃ l ∈ Ioo 0 σ, ∀ a : Family d b R s σ l δ K, Nonempty (LocalEstimates a A₀ ε)


theorem remaining_of_local_inputs (hΔ : 0 < Δ) (h : LocalInputs d ε) : Remaining d ε := by
  obtain ⟨b,hb,hu,hr⟩ := h
  refine ⟨b,hb,hu,?_⟩
  filter_upwards [hr,switch_bound d] with R hR hsw K hK δ hδ
  filter_upwards [hR K hK δ hδ, StripStep.uniform_raw d hΔ hb ε Local.phase] with A ha hw
  obtain ⟨B,hB⟩ := hw
  refine ⟨B,?_⟩
  filter_upwards [ha,hB] with s hs ht
  filter_upwards [hs] with σ hσ
  obtain ⟨l,hl,hf⟩ := hσ
  refine ⟨l,hl,fun a => ?_⟩
  obtain ⟨v⟩ := hf a
  exact local_estimates a hsw ht v

end Closing.Fold

