module

public import ClosingVerification.FiberInterior

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! An unconditional family-level version of the filtration used in
Section 3. No recurrence or periodic exclusion is asserted here. -/
noncomputable section
open Filter Topology Set
namespace Closing.Fold
open Local Global Filtration

theorem filtration {Δ b : ℝ} (d : Switch.Data Δ) (hb : 0 < b) (hu : b < 1/100) :
    ∀ᶠ R : ℝ in atTop, ∃ (K : Set Concrete.V) (δ : ℝ),
      IsCompact K ∧ Tolerance (equations d) K δ ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ l ∈ Ioo 0 σ,
      ∃ a : Family d b R s σ l δ K, ∃ O : Set Global.M, IsOpen O ∧
        (∀ v : ℝ, |v| ≤ 2*s^4 → chart true (Escape.centerMark v) ∈ O) ∧
        ∀ p : Rect s, Smooth (a.member p).stage.map ∧
          (a.member p).regions.Strict ((a.member p).stage.map : Global.M → Global.M) ∧
          ∀ᶠ g : Global.Diff in 𝓝 (a.member p).stage.map, ∀ x ∈ O,
            ∀ N, 0 < N → Function.IsPeriodicPt (g : Global.M → Global.M) N x →
              ∃ vs, elapsed vs = N ∧ OrbitList (g : Global.M → Global.M) (a.member p).regions x vs := by
  filter_upwards [global_trapping d hb hu] with R h
  obtain ⟨K,hK,ha⟩ := h
  obtain ⟨δ,hδ⟩ := switch_tolerance d.geom (Angular.Sample.smooth_quad d.B d.e).continuous hK
  refine ⟨K,δ,hK,hδ,?_⟩
  filter_upwards [ha δ hδ.1] with s hs
  filter_upwards [hs] with σ hσ
  intro l hl
  obtain ⟨a⟩ := hσ l hl
  let p₀ : Rect s := ⟨(0,0),by
    apply Tuning.mem_box.mpr
    dsimp only
    exact ⟨⟨neg_nonpos.mpr (by positivity),neg_nonpos.mpr (by positivity)⟩,
      by constructor <;> positivity⟩⟩
  exact ⟨a,a.neighborhood p₀,a.neighborhood_open p₀,
    fun _ h => a.marker_in p₀ (a.segment p₀ h),
    fun p => ⟨a.smooth p,(a.member p).strict,a.common_periods p₀ hδ p⟩⟩
#print axioms filtration
end Closing.Fold
