module

public import ClosingVerification.METErgLift

@[expose] public section
/-! Birkhoff averages in both time directions on a compact extension.
Project a full measure set via compact approximations to avoid any assumption
that the image of an arbitrary Borel set is Borel. -/
noncomputable section
open MeasureTheory Function Filter Set
open scoped Topology ENNReal
namespace Closing.MET
set_option maxHeartbeats 1000000

variable {X Y : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {d : ℕ}

omit [CompactSpace X] in
theorem project_ae {π : Y → X} (hc : Continuous π) {μ : Measure X}
    {ν : Measure Y} [IsFiniteMeasure ν] (hπ : ν.map π = μ) {P : Y → Prop}
    (hp : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, ∃ y, π y = x ∧ P y := by
  let A := toMeasurable ν {y | ¬ P y}
  have hA : ν A = 0 := (measure_toMeasurable _).trans (ae_iff.mp hp)
  let B := {x | ¬∃ y : Y, π y = x ∧ P y}
  change μ B = 0
  by_contra hne
  obtain ⟨K,hK,hcK,hlt⟩ := (measurableSet_toMeasurable ν {y | ¬ P y}).compl.exists_isCompact_sdiff_lt
    (measure_ne_top ν _) hne
  have hbk : B ⊆ (π '' K)ᶜ := by
    rintro _ hx ⟨y,hy,rfl⟩
    apply hx
    refine ⟨y,rfl,?_⟩
    by_contra hp'
    exact hK hy (subset_toMeasurable ν {z | ¬ P z} hp')
  have hpre : π ⁻¹' (π '' K)ᶜ ⊆ A ∪ (Aᶜ \ K) := by
    intro y hy
    by_cases h : y ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨h,fun hk => hy (mem_image_of_mem π hk)⟩
  have hin : μ B ≤ ν (Aᶜ \ K) := by
    calc
      μ B ≤ μ (π '' K)ᶜ := measure_mono hbk
      _ = ν (π ⁻¹' (π '' K)ᶜ) := by
        rw [←hπ, Measure.map_apply hc.measurable (hcK.image hc).isClosed.measurableSet.compl]
      _ ≤ ν (A ∪ (Aᶜ \ K)) := measure_mono hpre
      _ ≤ ν A + ν (Aᶜ \ K) := measure_union_le _ _
      _ = _ := by rw [hA, zero_add]
  exact hlt.not_ge hin

theorem ergodic_lift (f : X ≃ₜ X) (g : Y ≃ₜ Y) (π : Y → X) (hc : Continuous π)
    (hs : Function.Surjective π) (he : Function.Semiconj π g f)
    (μ : ProbabilityMeasure X) (hμ : Ergodic (f : X → X) (μ : Measure X))
    (u : Fin d → Y → ℝ) (hu : ∀ i, Continuous (u i)) :
    ∃ l : Fin d → ℝ, ∀ᵐ x ∂(μ : Measure X), ∃ y : Y, π y = x ∧ ∀ i,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, u i (g^[k] y)) / n) atTop (𝓝 (l i)) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, u i (g.symm^[k] y)) / n) atTop (𝓝 (l i)) := by
  obtain ⟨ν,hν,hproj⟩ := ergodic_extension f g f.continuous g.continuous π hc hs he μ hμ
  have hinv : Ergodic (g.symm : Y → Y) (ν : Measure Y) :=
    Ergodic.symm (e := g.toMeasurableEquiv) hν
  refine ⟨fun i => ∫ y, u i y ∂(ν : Measure Y), project_ae hc hproj (ae_all_iff.mpr ?_)⟩
  intro i
  have hi : Integrable (u i) (ν : Measure Y) :=
    (hu i).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact (ergodic_average hν (hu i).measurable hi).and (ergodic_average hinv (hu i).measurable hi)

#print axioms ergodic_lift
end Closing.MET
