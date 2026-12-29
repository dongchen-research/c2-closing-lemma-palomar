module

public import ClosingVerification.METErgBirkhoff
public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Dynamics.Ergodic.Extreme
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

@[expose] public section
/-! An ergodic probability lifts to an ergodic probability on a compact extension.
Start over a point generic for a countable family of test functions. Every weak
limit of the lifted empirical measures projects to the prescribed probability.
The compact convex set of invariant lifts is a face by ergodicity on the base. -/
noncomputable section
open MeasureTheory Function Filter Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace Closing.MET
set_option maxHeartbeats 1600000

variable {X Y : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem integral_cont (μ : Measure X) [IsProbabilityMeasure μ] :
    Continuous (fun h : C(X,ℝ) => ∫ x, h x ∂μ) := by
  apply LipschitzWith.continuous (K := 1)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  rw [←integral_sub (u.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (v.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact ((BoundedContinuousFunction.mkOfCompact (u-v)).norm_integral_le_norm μ).trans_eq
    (BoundedContinuousFunction.norm_mkOfCompact _)

private theorem lift_invariant (f : X → X) (g : Y → Y) (hg : Continuous g)
    (π : Y → X) (hc : Continuous π) (hs : Surjective π) (he : Semiconj π g f)
    (μ : ProbabilityMeasure X) (hμ : Ergodic f (μ : Measure X)) :
    ∃ ν : ProbabilityMeasure Y, MeasurePreserving g (ν : Measure Y) ν ∧
      (ν : Measure Y).map π = μ := by
  let u := TopologicalSpace.denseSeq C(X,ℝ)
  obtain ⟨x,hx⟩ := (ae_all_iff.mpr fun i : ℕ => ergodic_average hμ
    (u i).continuous.measurable
    ((u i).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).exists
  obtain ⟨y,hy⟩ := hs x
  let p (n : ℕ) := (empiricalMeasure g y n).toProbabilityMeasure
  obtain ⟨ν, -, hν⟩ := isCompact_univ.exists_mapClusterPt (u := p) (f := atTop) (by simp)
  refine ⟨ν,⟨hg.measurable,?_⟩,?_⟩
  · refine ext_of_forall_integral_eq_of_IsFiniteMeasure ?_
    intro v
    rw [integral_map hg.aemeasurable v.continuous.aestronglyMeasurable]
    apply ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hg hν (g := v)
    exact tendsto_integral_comp_sub_integral_empiricalMeasure_of_isBoundedUnder g y v
      (v.isBounded_range.subset (Set.range_comp_subset_range ..))
  obtain ⟨U,hU,hlim⟩ := mapClusterPt_iff_ultrafilter.mp hν
  have : IsProbabilityMeasure ((ν : Measure Y).map π) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  have hd : DenseRange u := TopologicalSpace.denseRange_denseSeq _
  have hint : (fun h : C(X,ℝ) => ∫ x, h x ∂(ν : Measure Y).map π) =
      (fun h : C(X,ℝ) => ∫ x, h x ∂(μ : Measure X)) := by
    apply hd.equalizer (integral_cont _) (integral_cont _)
    funext i
    simp only [Function.comp_apply]
    rw [integral_map hc.aemeasurable (u i).continuous.aestronglyMeasurable]
    have ht := ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace
      ((u i).continuous.comp hc) hlim
    apply tendsto_nhds_unique ht
    have hx' := ((tendsto_add_atTop_iff_nat 1).mpr (hx i)).mono_left hU
    refine hx'.congr (fun n => ?_)
    change birkhoffSum f (u i) (n+1) x / (↑(n+1) : ℝ) =
      ∫ z, ((u i) ∘ π) z ∂empiricalMeasure g y n
    rw [integral_empiricalMeasure_eq_birkhoffaverage,birkhoffAverage_apply_congr_ring NNReal ℝ,
      birkhoffAverage, smul_eq_mul, inv_mul_eq_div]
    congr 1
    unfold birkhoffSum
    refine Finset.sum_congr rfl ?_
    intro k _
    simp only [Function.comp_apply, he.iterate_right k y, hy]
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun w => congrFun hint w.toContinuousMap

private def eval (μ : ProbabilityMeasure X) (g : X →ᵇ ℝ) : ℝ :=
  ∫ x, g x ∂(μ : Measure X)

omit [CompactSpace X] in
private theorem eval_segment {α β γ : ProbabilityMeasure X} {a b : ℝ≥0∞}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    (he : a • (α : Measure X) + b • (β : Measure X) = (γ : Measure X)) :
    eval γ ∈ openSegment ℝ (eval α) (eval β) := by
  obtain ⟨ha',hb'⟩ := ENNReal.add_ne_top.mp (show a+b ≠ ∞ by rw [hab]; exact ENNReal.one_ne_top)
  refine ⟨a.toReal,b.toReal,ENNReal.toReal_pos ha.ne' ha',ENNReal.toReal_pos hb.ne' hb',?_,?_⟩
  · rw [← ENNReal.toReal_add ha' hb',hab,ENNReal.toReal_one]
  funext g
  change a.toReal • eval α g + b.toReal • eval β g = eval γ g
  unfold eval
  rw [← he, integral_add_measure ((g.integrable (α : Measure X)).smul_measure ha')
    ((g.integrable (β : Measure X)).smul_measure hb'), integral_smul_measure, integral_smul_measure]

theorem ergodic_extension (f : X → X) (g : Y → Y) (hf : Continuous f) (hg : Continuous g)
    (π : Y → X) (hc : Continuous π) (hs : Surjective π) (he : Semiconj π g f)
    (μ : ProbabilityMeasure X) (hμ : Ergodic f (μ : Measure X)) :
    ∃ ν : ProbabilityMeasure Y, Ergodic g (ν : Measure Y) ∧
      (ν : Measure Y).map π = μ := by
  let S := {p : ProbabilityMeasure Y | p.map g = p} ∩ {p : ProbabilityMeasure Y | p.map π = μ}
  have hS : IsCompact S := ((isClosed_eq (ProbabilityMeasure.continuous_map hg)
    continuous_id).inter (isClosed_eq (ProbabilityMeasure.continuous_map hc)
    (continuous_const (y := μ)))).isCompact
  obtain ⟨p,hp,hπ⟩ := lift_invariant f g hg π hc hs he μ hμ
  have ht : p ∈ S := ⟨ProbabilityMeasure.toMeasure_injective hp.map_eq,
    ProbabilityMeasure.toMeasure_injective hπ⟩
  have hE : Continuous (eval (X := Y)) :=
    continuous_pi fun g => ProbabilityMeasure.continuous_integral g
  obtain ⟨v,hext⟩ := (hS.image hE).extremePoints_nonempty (Set.Nonempty.image eval ⟨p,ht⟩)
  obtain ⟨ν,⟨hν,hν'⟩,rfl⟩ := hext.1
  have hproj : (ν : Measure Y).map π = μ := congrArg ProbabilityMeasure.toMeasure hν'
  refine ⟨ν,?_,hproj⟩
  apply Ergodic.of_mem_extremePoints
  rw [mem_extremePoints_iff_left]
  have hνi : MeasurePreserving g (ν : Measure Y) ν :=
    ⟨hg.measurable,congrArg ProbabilityMeasure.toMeasure hν⟩
  refine ⟨⟨hνi,inferInstance⟩,?_⟩
  rintro α ⟨hα,hα'⟩ β ⟨hβ,hβ'⟩ ⟨a,b,ha,hb,hab,heq⟩
  let A : ProbabilityMeasure Y := ⟨α,hα'⟩
  let B : ProbabilityMeasure Y := ⟨β,hβ'⟩
  have hA : MeasurePreserving f (α.map π) (α.map π) ∧ IsProbabilityMeasure (α.map π) :=
    ⟨(show MeasurePreserving π α (α.map π) from ⟨hc.measurable,rfl⟩).of_semiconj hα he hf.measurable,
      (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr hα'⟩
  have hB : MeasurePreserving f (β.map π) (β.map π) ∧ IsProbabilityMeasure (β.map π) :=
    ⟨(show MeasurePreserving π β (β.map π) from ⟨hc.measurable,rfl⟩).of_semiconj hβ he hf.measurable,
      (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr hβ'⟩
  have hsum : a • (α.map π) + b • (β.map π) = (μ : Measure X) := by
    rw [←hproj,←heq,Measure.map_add _ _ hc.measurable,Measure.map_smul a hc.aemeasurable,
      Measure.map_smul b hc.aemeasurable]
  have hAS : A ∈ S := ⟨ProbabilityMeasure.toMeasure_injective hα.map_eq,
    ProbabilityMeasure.toMeasure_injective (hμ.mem_extremePoints.2 hA hB ⟨a,b,ha,hb,hab,hsum⟩)⟩
  have hBS : B ∈ S := ⟨ProbabilityMeasure.toMeasure_injective hβ.map_eq,
    ProbabilityMeasure.toMeasure_injective (hμ.mem_extremePoints.2 hB hA
      ⟨b,a,hb,ha, (add_comm b a).trans hab, (add_comm _ _).trans hsum⟩)⟩
  have hEq : eval A = eval ν :=
    hext.2 (mem_image_of_mem eval hAS) (mem_image_of_mem eval hBS) (eval_segment ha hb hab heq)
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure (fun g => congrFun hEq g)

#print axioms ergodic_extension
end Closing.MET
