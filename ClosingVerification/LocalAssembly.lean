module

public import ClosingVerification.Assembly
public import ClosingVerification.CarryOvals
public import ClosingVerification.FilterNominal
public import ClosingVerification.NominalAngle
public import ClosingVerification.Stage

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Sufficient conditions on the local model. The patch family,
isolation estimates, recursive links and estimates for perturbed
maps still have to be constructed. -/
noncomputable section
namespace Closing.Global
open Filter Topology Switch Filtration CarryImprovement Window
variable {Δ ε s A₀ B R b δ : ℝ} {d : Data Δ} {K : Set Concrete.V}

/-- Samples come from the actual twelve ovals of the switch. -/
def Sampled (d : Data Δ) (s A₀ B ε : ℝ) (a : Seed) (vs : List Carry.Visit) : Prop :=
  ∃ (tail : ℕ → Tail) (w : ℕ → Window.LinkScalars),
  let f := Switch.trace s a tail
  Window.SmallLinks ε (w 0) ∧
  (∀ i, (∀ j < i, Window.mass (f j) ≤ 1) → 0 < (Carry.layer vs i).length →
    f i ∈ Window.box B) ∧
  (∀ i, (∀ j ≤ i, Window.mass (f j) ≤ 1) → 0 < (Carry.layer vs i).length →
    (∀ j ≤ i, Window.SmallLinks ε (w j)) →
    CarryTrace.Circuit (i+1) (Carry.layer vs i) ∧
    Coordinates s (f i) (centerD (w i)) ∧
    Nonempty (Measured d.τ A₀ s (centerD (w i)) (inc s (f i)) (shift s (f i))) ∧
    Nonempty (Central d.response A₀ s (f i) (centerD (w i)) (weightedD (centerD (w (i+1))))) ∧
    (∀ e, ∃ (y z : ℝ) (a b : Fin 4), |y - DigitsReal.digit a| ≤ 2*Δ ∧
      |z - DigitsReal.digit b| ≤ 2*Δ ∧ |y - z - w (i+1) e 0| ≤ Δ) ∧
    (∀ e t, |t| ≤ 21/10 → |w (i+1) e t - w (i+1) e 0| ≤ Δ))

theorem rounds_of_samples {vs : List Carry.Visit} {a : Seed} (h : Sampled d s A₀ B ε a vs)
    (ho : OvalBounds A₀ R d.τ) : RoundInput d s A₀ B R ε a vs := by
  obtain ⟨t,w,h₁,h₂,h₃⟩ := h
  refine ⟨t,w,h₁,h₂,?_⟩
  intro i hi hp hw
  obtain ⟨hc,hx,⟨m⟩,hr,he,hy⟩ := h₃ i hi hp hw
  exact ⟨hc,hx,⟨from_ovals d.geom.ovals ho m⟩,hr,he,hy⟩

structure PatchData (d : Data Δ) (s A₀ B ε b : ℝ) (K : Set Concrete.V)
    (δ : ℝ) (p : Tuning.Point) where
  stage : Local.Stage
  quad : stage.model.B = d.B
  scale : stage.model.r = s^4
  params : (stage.model.ξ,stage.model.ζ) = p
  rate : stage.model.rates.b = b
  expansion : stage.model.rates.a = b / s^4
  regions : Regions M
  openSet : IsOpen regions.O
  inside : regions.O ⊆ regions.safe
  marked : ∀ y ∈ regions.O, regions.side y = true
  strict : regions.Strict (stage.map : M → M)
  charts : Charts M
  test : charts.Nominal (equations d) K δ regions (stage.map : M → M)
  diagram : stage.Diagram regions.O
  seed : Diff → Seed
  nominal : seed stage.map = Switch.base b Local.phase
  varies : ContinuousAt seed stage.map
  estimates : ∀ᶠ g : Diff in 𝓝 stage.map, ∀ x ∈ regions.O, ∀ vs,
    OrbitList (g : M → M) regions x vs → Sampled d s A₀ B ε (seed g) vs

def PatchData.member {p : Tuning.Point} (m : PatchData d s A₀ B ε b K δ p)
    (ho : OvalBounds A₀ R d.τ) : Member d s A₀ B R ε b Local.phase K δ where
  f := m.stage.map
  smooth := m.stage.smooth
  regions := m.regions
  openSet := m.openSet
  inside := m.inside
  marked := m.marked
  strict := m.strict
  arrows := by
    have h := m.charts.persist _ _ _ (Angular.Sample.smooth_quad d.B d.e).continuous
      (fun f : Diff => (f : M → M)) eval_cont m.test
    exact h.mono fun _ ha => ⟨_,ha⟩
  links := m.stage.links m.diagram
  seed := m.seed
  nominal := m.nominal
  varies := m.varies
  bounds := m.estimates.mono fun _ h x hx vs hv => rounds_of_samples (h x hx vs hv) ho

def firstDisplacement (r : ℝ) (p : Tuning.Point) (x : ℝ) :=
  1 - (r*(1-p.1)-(1+p.2)*(r*x))/r - x

theorem first_formula (hr : 0 < s) (p : Tuning.Point) (x : ℝ) :
    firstDisplacement (s^4) p x = p.1 + p.2*x := by
  unfold firstDisplacement
  field_simp
  ring

structure PatchFamily (d : Data Δ) (s A₀ B ε b : ℝ) (K : Set Concrete.V) (δ : ℝ) where
  scalar : Tuning.Sequence
  ok : ℕ → Tuning.Point → Prop
  mark : ∀ p ∈ Tuning.parameterBox (s^10),
    scalar 0 p = firstDisplacement (s^4) p ∧ ok 0 p
  cont : ∀ n, ContinuousOn (Tuning.pairs scalar n)
    (Tuning.admissible (s^4) (s^10) scalar ok n)
  advance : ∀ n, ∀ p ∈ Tuning.admissible (s^4) (s^10) scalar ok (n+1),
    (∀ x ∈ Tuning.intervals (s^4), ∃ U V,
      Tuning.ChainAt (s^4) (s^10) (scalar n p) (scalar (n+1) p) x U V) ∧ ok (n+1) p
  patch : ∀ p ∈ Tuning.parameterBox (s^10),
    (∀ n, Tuning.pairs scalar n p ∈ Tuning.parameterBox (s^10) ∧
      Tuning.Tangent (s^4) (s^10) (scalar n p) ∧ ok n p) →
      Nonempty (PatchData d s A₀ B ε b K δ p)

def LocalConstruction (d : Data Δ) (ε : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < 1/100 ∧ ∃ K : Set Concrete.V, IsCompact K ∧
    ∀ δ, Tolerance (equations d) K δ →
      ∀ᶠ A₀ in atTop, ∃ B : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 0, Nonempty (PatchFamily d s A₀ B ε b K δ)

theorem realization_of_local (h : LocalConstruction d ε) : Realization d ε := by
  obtain ⟨b,hb,hb',K,hk,h⟩ := h
  refine ⟨b,Local.phase,hb,by linarith,Local.phase_irrational,K,hk,?_⟩
  intro δ ht
  obtain ⟨A,⟨R,ho⟩,B,hf⟩ := ((oval_constants d.τpos d.geom.ovals).and (h δ ht)).exists
  refine ⟨A,B,R,by linarith [ho.large],ho.pos,?_⟩
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  filter_upwards [hp,hf] with s hs hx
  obtain ⟨m⟩ := hx
  refine ⟨m.scalar,m.ok,?_,m.cont,m.advance,?_⟩
  · intro p hp
    obtain ⟨he,hp'⟩ := m.mark p hp
    exact ⟨by rw [he]; exact first_formula hs p,hp'⟩
  · intro p hp ha
    obtain ⟨a⟩ := m.patch p hp ha
    exact ⟨a.member ho⟩

end Closing.Global
