module

public import ClosingVerification.FiberMarker
public import ClosingVerification.FiberJoint
public import ClosingVerification.GlobalTrapping

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A common open neighborhood of the compact marker for the whole
rectangle. Strict arrows have the prescribed formulas on open subsets
of the product of the two spheres. -/
noncomputable section
open scoped Manifold ContDiff
namespace Closing.Fold.Family
open Local Local.Escape Local.Escape.FilterData Global Filtration Set Filter Topology

variable {Δ b s σ l R δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Family d b R s σ l δ K) (p : Rect s)

def markerSet := chart true '' marker a.r.σ R
def neighborhood := chart true '' markDomain (model d a.r a.scale p) R

theorem neighborhood_open : IsOpen (a.neighborhood p) :=
  chart_open true _ (markDomain_open _ _)

include p in
theorem compact_marker : IsCompact a.markerSet :=
  (marker_compact (s := model d a.r a.scale p) a.small.σ (zero_lt_one.trans_le a.radius)).image
    (chart_cont true)

theorem marker_in : a.markerSet ⊆ a.neighborhood p :=
  image_mono (marker_domain (s := model d a.r a.scale p) a.small.σ (zero_lt_one.trans_le a.radius))

/-- A single open set fits in all the marked regions because the base
part of the mark is independent of the two tuning parameters. -/
theorem common (q : Rect s) : a.neighborhood p ⊆ (a.member q).regions.O := by
  rintro _ ⟨x,hx,rfl⟩
  exact (a.member q).mark_domain a.base hx

include p in
theorem segment {v : ℝ} (hv : |v| ≤ 2*s^4) :
    chart true (centerMark v) ∈ a.markerSet :=
  ⟨_,center_mem (r := s^4) (s := model d a.r a.scale p) a.r.hσ
    (by linarith [a.radius,a.scale.shift]) (by positivity) hv,rfl⟩

theorem marked_open :
    IsOpen (a.member p).regions.O ∧ (a.member p).regions.O.Nonempty ∧
    ∀ v : ℝ, |v| ≤ 2*s^4 → chart true (centerMark v) ∈ (a.member p).regions.O := by
  have h (v : ℝ) (hv : |v| ≤ 2*s^4) :=
    (a.common p p) ((a.marker_in p) (a.segment p hv))
  exact ⟨(a.member p).openSet,⟨_,h 0 (by rw [abs_zero]; positivity)⟩,h⟩

theorem common_periods (tol : Tolerance (equations d) K δ) (q : Rect s) :
    ∀ᶠ g : Global.Diff in 𝓝 (a.member q).stage.map, ∀ x ∈ a.neighborhood p,
      ∀ N, 0 < N → Function.IsPeriodicPt (g : M → M) N x →
        ∃ vs, elapsed vs = N ∧ OrbitList (g : M → M) (a.member q).regions x vs :=
  (a.periods q tol).mono fun _ hg x hx => hg x ((a.common p q) hx)

theorem exact_near (i : Fin 4) (x : Model) (h : x ∈ inner (model d a.r a.scale p) R i) :
    ((a.member p).stage.map : M → M) =ᶠ[𝓝 (chart (source i) x)]
      fun y => chart (target i) ((model d a.r a.scale p).step i (recover (source i) y)) := by
  have ho := chart_open (source i) _ (inner_open (model d a.r a.scale p) R i)
  filter_upwards [ho.mem_nhds (mem_image_of_mem _ h)] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  rw [recover_chart]
  exact ((a.member p).local_step a.base i z hz).self_of_nhds

#print axioms marked_open
#print axioms common_periods
#print axioms exact_near
end Closing.Fold.Family

