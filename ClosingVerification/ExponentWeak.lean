module

public import ClosingVerification.Short.FiniteRecurrence
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section
/-! Discarding a fixed number of iterates at either end does not affect the
support test for any weak accumulation point of the empirical measures. -/
noncomputable section
open MeasureTheory Function Filter Set
open scoped Topology ENNReal NNReal
namespace Closing.FiniteVisits
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem edge_bound {T : X → X} {x : X} {U : Set X} (hU : IsOpen U)
    {N k : ℕ} (hN : 0 < N)
    (h : ∀ i, k ≤ i → i+k < N → T^[i] x ∉ U) :
    empiricalMeasure T x (N-1) U ≤ ENNReal.ofReal (2 * k / (N : ℝ)) := by
  classical
  let D := Finset.range k ∪ Finset.Ico (N-k) N
  let I := (Finset.range N).filter (fun i => T^[i] x ∈ U)
  have hID : I ⊆ D := by
    intro i hi
    obtain ⟨hi,hu⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hi
    simp only [D,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
    by_contra hh
    exact h i (by omega) (by omega) hu
  have hc : I.card ≤ 2 * k := by
    refine (Finset.card_le_card hID).trans ?_
    have hd := Finset.card_union_le (Finset.range k) (Finset.Ico (N-k) N)
    rw [Finset.card_range,Nat.card_Ico] at hd
    unfold D
    omega
  rw [← ENNReal.ofReal_toReal (measure_ne_top (empiricalMeasure T x (N-1)) U)]
  apply ENNReal.ofReal_le_ofReal
  change (empiricalMeasure T x (N-1)).real U ≤ _
  rw [← integral_indicator_one hU.measurableSet,
    integral_empiricalMeasure_eq_birkhoffaverage, birkhoffAverage_apply_congr_ring NNReal ℝ,
    birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div, Nat.sub_add_cancel hN]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : ∑ i ∈ Finset.range N, U.indicator (1 : X → ℝ) (T^[i] x) = (I.card : ℝ) := by
    simpa only [Set.indicator,Pi.one_apply] using
      Finset.sum_boole (R := ℝ) (fun i => T^[i] x ∈ U) (Finset.range N)
  rw [he]
  exact_mod_cast hc

theorem support_aux {T : X → X} {x : ℕ → X} {N : ℕ → ℕ} {μ : ProbabilityMeasure X}
    (ht : Tendsto N atTop atTop)
    (hμ : MapClusterPt μ atTop
      (fun n => (empiricalMeasure T (x n) (N n - 1)).toProbabilityMeasure))
    {y : X} (hy : y ∈ (μ : Measure X).support)
    {O : Set X} (hO : IsOpen O) (hyO : y ∈ O) (k : ℕ) :
    y ∈ closure {z | ∃ n i, k ≤ i ∧ i+k < N n ∧ z = T^[i] (x n) ∧ z ∈ O} := by
  apply mem_closure_iff.mpr
  intro V hV hyV
  by_contra he
  have hU := hV.inter hO
  have hp := (Measure.mem_support_iff_forall _).mp hy _ (hU.mem_nhds ⟨hyV,hyO⟩)
  obtain ⟨F,hF,hu⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  have hd : Tendsto (fun n => 2 * (k : ℝ) / (N n : ℝ)) (F : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (ht.mono_left hF))
  have hd' := (ENNReal.tendsto_ofReal hd).liminf_eq
  rw [ENNReal.ofReal_zero] at hd'
  apply hp.not_ge
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hu hU).trans
    ((liminf_le_liminf ?_).trans hd'.le)
  filter_upwards [(ht.mono_left hF).eventually (eventually_gt_atTop 0)] with n hn
  apply edge_bound hU hn
  intro i hi hi' hz
  exact he ⟨_,hz.1,n,i,hi,hi',rfl,hz.2⟩

#print axioms support_aux
end Closing.FiniteVisits

