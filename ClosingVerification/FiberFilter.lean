module

public import ClosingVerification.FiberNominal
public import ClosingVerification.FiberScale
public import ClosingVerification.PolarBase

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The same stage realizes the exact arrows, the strict global
traps and all four nominal graph tests on the compact manifold. -/
noncomputable section
open scoped Manifold ContDiff
namespace Closing.Local.Escape
open Angular Global Filtration Set Filter Topology

structure FilterData (b : Box) (s : Formulas) (H : Base ≃ₘ[ℝ] Base)
    (C : Fin 4 → Collar) (R : ℝ) (E : Sample.OutputEquiv)
    (K : Set Concrete.V) (δ : ℝ) where
  stage : Stage
  model : stage.model = s
  agreement : stage.A = windows b R C
  base : stage.data.H = H
  labels : Labels b
  strict : (labels.regions stage C R).Strict (stage.map : M → M)
  charts : Charts M
  read : Realizes b R s.r E charts
  test : charts.Nominal (Sample.inCoordinates s.B E) K δ
    (labels.regions stage C R) (stage.map : M → M)

variable {b : Box} {s : Formulas} {H : Base ≃ₘ[ℝ] Base}
    {C : Fin 4 → Collar} {R : ℝ} {E : Sample.OutputEquiv}
    {K : Set Concrete.V} {δ : ℝ}

namespace FilterData
variable (d : FilterData b s H C R E K δ)

def regions := d.labels.regions d.stage C R
theorem openSet : IsOpen d.regions.O := d.labels.openSet _ _ _
theorem inside : d.regions.O ⊆ d.regions.safe := d.labels.inside_safe _ _ _
theorem marked : ∀ y ∈ d.regions.O, d.regions.side y = true := d.labels.marked _ _ _

theorem step (i : Fin 4) (x : Model)
    (hx : Bounded b R (source i) x) (hp : basePos (source i) x ∈ (C i).K) :
    d.stage.map (chart (source i) x) = chart (target i) (s.step i x) := by
  rw [d.stage.chart_eq i x (by rw [d.agreement]; exact ⟨hx,hp⟩),d.model]

theorem persist :
    ∀ᶠ g : Global.Diff in 𝓝 d.stage.map,
      ArrowBounds (g : M → M) d.regions d.charts.values (Sample.inCoordinates s.B E) K δ :=
  d.charts.persist _ _ _ (Sample.smooth_quad s.B E).continuous
    (fun g : Global.Diff => (g : M → M)) eval_cont d.test

theorem periods (tol : Tolerance (Sample.inCoordinates s.B E) K δ) :
    ∀ᶠ g : Global.Diff in 𝓝 d.stage.map, ∀ x ∈ d.regions.O,
      ∀ N, 0 < N → Function.IsPeriodicPt (g : M → M) N x →
        ∃ vs, elapsed vs = N ∧ OrbitList (g : M → M) d.regions x vs := by
  apply persist_filter (fun g : Global.Diff => (g : M → M)) eval_cont d.strict
    d.inside d.marked tol
  exact d.persist.mono fun _ h => ⟨_,h⟩

end FilterData

theorem filtered {B : Sample.Polar} {Δ τ ρ : ℝ}
    (hg : Geometric Δ τ ρ (Sample.inCoordinates B E)) (b : Box) (L : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ (s : Formulas), s.B = B →
      s.r ∈ Icc (0:ℝ) (1/2) → Fast s.rates →
      ∀ (H : Base ≃ₘ[ℝ] Base) (C : Fin 4 → Collar), BaseSupport H →
      BaseConditions b H C → InverseRows b s H C →
      (∀ i j, i ≠ j → Disjoint (C i).U (C j).U) → ClockBound (C 2) L →
      ∀ (M δ : ℝ) (K : Set Concrete.V), ReadBound b M → Tests s E M R δ →
      SwitchBox b R s.r K → Nonempty (FilterData b s H C R E K δ) := by
  obtain ⟨R₀,hR₀,he⟩ := trapping_stage hg L
  refine ⟨R₀,hR₀,?_⟩
  intro R hR s hs hr hf H C hc hb hi hd hl m δ K hm ht hk
  obtain ⟨st,hst,ha,hh,hp⟩ := he R hR s hs hr hf (windows b R C) H hc C hl hd
    (fun _ _ h => h.2) (hi.table R) (compact_windows b R C 2)
  have hr' : 0 < R := zero_lt_one.trans_le (hR₀.trans hR)
  obtain ⟨a⟩ := labels_exist b
  have hb' : BaseConditions b st.data.H C := by rw [hh]; exact hb
  have hc' : Covers b R C st.A := by rw [ha]; exact fun _ _ x y => ⟨x,y⟩
  subst s
  obtain ⟨c,hc,hn⟩ := nominal_tests a hr' hb' hc' hm ht hk
  exact ⟨⟨st,rfl,ha,hh,a,a.strict st C R hr' hb' hp,c,hc,hn⟩⟩

#print axioms filtered
#print axioms FilterData.periods
end Closing.Local.Escape

