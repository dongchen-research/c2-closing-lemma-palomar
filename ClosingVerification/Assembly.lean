module

public import ClosingVerification.PolarBase
public import ClosingVerification.SwitchScales
public import ClosingVerification.GlobalModel
public import ClosingVerification.TuningAffine
public import ClosingVerification.Filter
public import ClosingVerification.Unfold

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Logical assembly of the recurrence and exclusion arguments. The missing
geometric and analytic construction is isolated in the Realization proposition. -/
noncomputable section
namespace Closing.Global
open Filter Topology Switch Filtration
variable {Δ ε s A₀ B R b θ : ℝ}
def equations (d : Data Δ) := Angular.Sample.inCoordinates d.B d.e

/-- One perturbation supplies one switch jet shared by every proposed
orbit. Higher coefficients and scalar link functions can depend on
the orbit being analyzed. -/
def RoundInput (d : Data Δ) (s A₀ B R ε : ℝ) (a : Seed) (vs : List Carry.Visit) : Prop :=
  ∃ (tail : ℕ → Tail) (w : ℕ → Window.LinkScalars),
  let f := Switch.trace s a tail
  Window.SmallLinks ε (w 0) ∧
  (∀ i, (∀ j < i, Window.mass (f j) ≤ 1) → 0 < (Carry.layer vs i).length →
    f i ∈ Window.box B) ∧
  (∀ i, (∀ j ≤ i, Window.mass (f j) ≤ 1) → 0 < (Carry.layer vs i).length →
    (∀ j ≤ i, Window.SmallLinks ε (w j)) →
    CarryTrace.Circuit (i+1) (Carry.layer vs i) ∧
    Window.LocalRound d.response A₀ R s Δ (f i) (w i) (w (i+1)))

/-- Data at a single choice of the nominal map. The tolerances are
fixed for the whole neighborhood, before the period or visits. -/
structure Member (d : Data Δ) (s A₀ B R ε b θ : ℝ) (K : Set Concrete.V) (δ : ℝ) where
  f : Diff
  smooth : Smooth f
  regions : Regions M
  openSet : IsOpen regions.O
  inside : regions.O ⊆ regions.safe
  marked : ∀ y ∈ regions.O, regions.side y = true
  strict : regions.Strict (f : M → M)
  arrows : ∀ᶠ g : Diff in 𝓝 f, ∃ c, ArrowBounds (g : M → M) regions c (equations d) K δ
  links : Unfold.Links (f : M → M) regions.O
  seed : Diff → Seed
  nominal : seed f = base b θ
  varies : ContinuousAt seed f
  bounds : ∀ᶠ g : Diff in 𝓝 f, ∀ x ∈ regions.O, ∀ vs,
    OrbitList (g : M → M) regions x vs → RoundInput d s A₀ B R ε (seed g) vs

variable {d : Data Δ} {K : Set Concrete.V} {δ : ℝ}

theorem conclude {L : ℕ} (m : Member d s A₀ B R ε b θ K δ)
    (ht : Tolerance (equations d) K δ) (hb : 0 < b) (hs : 0 < s)
    (hscale : ∀ᶠ u : ℝ × ℝ in 𝓝 (b,θ),
       Window.Scales d.response L A₀ B R Δ ε (s,u)) : Statement := by
  obtain ⟨x,hx,hrec⟩ := Unfold.recurrence m.links
  refine ⟨m.f,m.smooth,x,hrec,m.regions.O,m.openSet,hx,?_⟩
  have hp := persist_filter (fun g : Diff => (g : M → M)) eval_cont m.strict m.inside
    m.marked ht m.arrows
  have hv : Tendsto m.seed (𝓝 m.f) (𝓝 (base b θ)) := by
    rw [← m.nominal]; exact m.varies.tendsto
  have hu : Tendsto (fun g => (m.seed g).1) (𝓝 m.f) (𝓝 (b,θ)) :=
    (continuous_fst.tendsto (base b θ)).comp hv
  filter_upwards [hp,m.bounds,hv.eventually (initial hs hb L),hu.eventually hscale]
    with g hfil hr hi hu'
  intro y hy n hn hper
  obtain ⟨vs,_,ho⟩ := hfil y hy n hn hper
  obtain ⟨t,w,hmark,hbox,hstep⟩ := hr y hy vs ho
  refine Window.no_cycle_from_rounds (f := Switch.trace s (m.seed g) t)
    (w := w) hu' ?_ ho.nonempty
  exact ⟨⟨(m.seed g).2.1,hi.2.1,fun i => step hi.1 hs i _ _⟩,
    hi.2.2 t,hmark,hbox,hstep⟩

/-- A family before selection of the parameter pair. The derivative and
comparison hypotheses are required only on the admissible prefix. -/
structure Family (d : Data Δ) (s A₀ B R ε b θ : ℝ) (K : Set Concrete.V) (δ : ℝ) where
  scalar : Tuning.Sequence
  ok : ℕ → Tuning.Point → Prop
  mark : ∀ p ∈ Tuning.parameterBox (s^10),
    (∀ x, scalar 0 p x = p.1 + p.2*x) ∧ ok 0 p
  cont : ∀ n, ContinuousOn (Tuning.pairs scalar n)
    (Tuning.admissible (s^4) (s^10) scalar ok n)
  advance : ∀ n, ∀ p ∈ Tuning.admissible (s^4) (s^10) scalar ok (n+1),
    (∀ x ∈ Tuning.intervals (s^4), ∃ U V,
      Tuning.ChainAt (s^4) (s^10) (scalar n p) (scalar (n+1) p) x U V) ∧ ok (n+1) p
  realize : ∀ p ∈ Tuning.parameterBox (s^10),
    (∀ n, Tuning.pairs scalar n p ∈ Tuning.parameterBox (s^10) ∧
      Tuning.Tangent (s^4) (s^10) (scalar n p) ∧ ok n p) →
      Nonempty (Member d s A₀ B R ε b θ K δ)

theorem small : ∀ᶠ s : ℝ in 𝓝[>] 0, Tuning.Small (s^4) (s^10) := by
  have he (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) :
      ∀ᶠ s : ℝ in 𝓝[>] 0, s^n ≤ a := by
    have ht : Tendsto (fun s : ℝ => s^n) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_pow hn.ne'] using h.pow n
    exact (ht.eventually (gt_mem_nhds ha)).mono fun _ h => le_of_lt h
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  filter_upwards [hp,he 4 (by decide) (1/10) (by norm_num),
    he 10 (by decide) (1/10000000000) (by norm_num),
    he 6 (by decide) (1/1101000000) (by norm_num)] with s hs hr hq ht
  refine ⟨by positivity,hr,by positivity,hq,?_⟩
  linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ s^4 by positivity)]

/-- Analytic and geometric realization still required of the saddle model.
The base rate, chart box and regularity constants precede the small scale. -/
def Realization (d : Data Δ) (ε : ℝ) : Prop :=
  ∃ b θ : ℝ, 0 < b ∧ b < 1 ∧ Irrational θ ∧
  ∃ K : Set Concrete.V, IsCompact K ∧
  ∀ δ, Tolerance (equations d) K δ →
    ∃ A₀ B R : ℝ, 1 ≤ A₀ ∧ 0 < R ∧
    ∀ᶠ s : ℝ in 𝓝[>] 0, Nonempty (Family d s A₀ B R ε b θ K δ)

theorem of_family (hΔ : 0 < Δ) (he : 100*Δ < ε)
    (hsep : CarryImprovement.Separated Δ) (h : Realization d ε) : Statement := by
  obtain ⟨b,θ,hb,h1,hθ,K,hK,hh⟩ := h
  obtain ⟨δ,hδ⟩ := switch_tolerance d.geom (Angular.Sample.smooth_quad d.B d.e).continuous hK
  obtain ⟨L,_,hL⟩ := Window.scales d.detect hb h1 hθ hΔ he hsep
  obtain ⟨A₀,B,R,hA,hR,hfam⟩ := hh δ hδ
  obtain ⟨s,hs,hu,⟨fam⟩⟩ := (small.and ((hL A₀ B R hA hR).and hfam)).exists
  obtain ⟨p,hp,ht⟩ := Tuning.select_chain hs fam.scalar fam.ok fam.mark fam.cont fam.advance
  obtain ⟨m⟩ := fam.realize p hp ht
  exact conclude m hδ hb hu.self_of_nhds.pos hu

end Closing.Global
