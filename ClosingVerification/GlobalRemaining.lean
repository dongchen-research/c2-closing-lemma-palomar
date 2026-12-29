module

public import ClosingVerification.MixedUniform
public import ClosingVerification.GlobalLinks
public import ClosingVerification.GlobalFilter
public import ClosingVerification.FiberPerturb
public import ClosingVerification.LinkHessian

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! The remaining analytic hypotheses for the particular family.
The geometric realization, trapping, charts, mixed inverse and recentering
are constructed in this implication. -/
noncomputable section
set_option maxHeartbeats 1800000
open Filter Set Topology
namespace Closing.Fold
open Local Global Filtration
variable {Δ b R s σ l δ ε A₀ B : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Family d b R s σ l δ K)

structure Observations (p : Rect s) (A₀ B ε : ℝ) {C : Mixed.Frame (Mixed.nominal a p)} (c : Mixed.Verified a p C) where
  β : Global.Diff → ℝ
  θ : Global.Diff → ℝ
  ratio : Global.Diff → ℝ
  nominal : β (Mixed.nominal a p) = b ∧ θ (Mixed.nominal a p) = Local.phase ∧
    ratio (Mixed.nominal a p) = 1
  varies : ContinuousAt β (Mixed.nominal a p) ∧ ContinuousAt θ (Mixed.nominal a p) ∧
    ContinuousAt ratio (Mixed.nominal a p)
  bounds : ∀ᶠ g : Global.Diff in 𝓝 (Mixed.nominal a p), ∀ x ∈ (a.member p).regions.O, ∀ vs,
    OrbitList (g : Global.M → Global.M) (a.member p).regions x vs →
    Sampled d s A₀ B ε (c.recentered.seed (s^4) β θ ratio g) vs

theorem patch (p : Rect s) (m : a.Matches p) {C : Mixed.Frame (Mixed.nominal a p)} (c : Mixed.Verified a p C)
    (h : Observations a p A₀ B ε c) :
    Nonempty (PatchData d s A₀ B ε b K δ p.val) := by
  let t := a.member p
  refine ⟨⟨t.stage,?_,?_,?_,?_,?_,t.regions,t.openSet,t.inside,t.marked,t.strict,
    t.charts,t.test,a.diagram p m,c.recentered.seed (s^4) h.β h.θ h.ratio,?_,?_,h.bounds⟩⟩
  · rw [t.model]; rfl
  · rw [t.model]; rfl
  · rw [t.model]; rfl
  · rw [t.model]; exact a.rate
  · rw [t.model]; exact a.expansion
  · have he := c.recentered.seed_zero (s^4) h.β h.θ h.ratio h.nominal.2.2
    rw [h.nominal.1,h.nominal.2.1] at he
    exact he
  · exact c.recentered.seed_cont _ _ _ _ h.varies.1 h.varies.2.1 h.varies.2.2

/-- A link comparison is needed only at admissible parameters. The
last two hypotheses concern the pair passing all the preceding tests. -/
structure Estimates (A₀ B ε : ℝ) where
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
    Nonempty (a.Matches p) ∧ ∃ C : Mixed.Frame (Mixed.nominal a p),
      ∀ c : Mixed.Verified a p C, Nonempty (Observations a p A₀ B ε c)

theorem patch_family (h : Estimates a A₀ B ε) : Nonempty (PatchFamily d s A₀ B ε b K δ) := by
  refine ⟨⟨h.scalar,h.ok,h.mark,h.cont,?_,?_⟩⟩
  · intro n p hp
    obtain ⟨j,k⟩ := h.localStep n p hp
    exact ⟨LinkRound.Data.advance j,k⟩
  · intro p hp ha
    let q : Rect s := ⟨p,hp⟩
    obtain ⟨⟨m⟩,C,hy⟩ := h.limits q ha
    obtain ⟨c⟩ := Mixed.verified a q C
    obtain ⟨o⟩ := hy c
    exact patch a q m c o

/-- Only link data and orbit estimates remain. R is the fiber radius,
s⁴ the ratio b/a, σ the transverse rate, and l the strong rate λ. -/
def Remaining (d : Switch.Data Δ) (ε : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < 1/100 ∧
    ∀ᶠ R : ℝ in atTop, ∀ K : Set Concrete.V, IsCompact K →
    ∀ δ : ℝ, Tolerance (equations d) K δ →
    ∀ᶠ A₀ in atTop, ∃ B : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0,
    ∃ l ∈ Ioo 0 σ, ∀ a : Family d b R s σ l δ K, Nonempty (Estimates a A₀ B ε)

theorem construct (h : Remaining d ε) : LocalConstruction d ε := by
  obtain ⟨b,hb,hu,he⟩ := h
  obtain ⟨R,hR,K,hK,ht⟩ := (he.and (global_trapping d hb hu)).exists
  refine ⟨b,hb,hu,K,hK,fun δ hδ => ?_⟩
  filter_upwards [hR K hK δ hδ] with A hA
  obtain ⟨B,hB⟩ := hA
  refine ⟨B,?_⟩
  filter_upwards [hB,ht δ hδ.1] with s hs hr
  obtain ⟨σ,⟨l,hl,h⟩,hf⟩ := (hs.and hr).exists
  obtain ⟨a⟩ := hf l hl
  obtain ⟨v⟩ := h a
  exact patch_family a v

end Closing.Fold
