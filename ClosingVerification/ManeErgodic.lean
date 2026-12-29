module

public import Mathlib.Dynamics.Ergodic.Extreme
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

@[expose] public section
noncomputable section
open MeasureTheory Function Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
namespace Closing.Mane
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-! A compact maximizing face of the invariant probabilities has an extreme
point. It is an extreme invariant probability and hence is ergodic. -/

private theorem face_bound {a b x y m : ℝ≥0∞}
    (ha : 0 < a) (hab : a+b=1) (hy : y ≤ m) (hfin : y ≠ ∞)
    (hm : m ≤ a*x+b*y) : m ≤ x := by
  obtain ⟨ha',hb'⟩ := ENNReal.add_ne_top.mp (show a+b ≠ ∞ by rw [hab]; exact ENNReal.one_ne_top)
  by_contra! hx
  have ht : a*x+b*y < a*m+b*m :=
    ENNReal.add_lt_add_of_lt_of_le (ENNReal.mul_ne_top hb' hfin)
      (ENNReal.mul_lt_mul_right ha.ne' ha' hx) (mul_le_mul_of_nonneg_left hy (bot_le : (0:ℝ≥0∞) ≤ b))
  rw [← add_mul, hab, one_mul] at ht
  exact ht.not_ge hm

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

/-- Given an invariant probability and a compact set, an ergodic probability
can be chosen with at least as much mass on that set. -/
theorem ergodic_max {f : X → X} {K : Set X} (hf : Continuous f)
    (hK : IsCompact K) (μ : ProbabilityMeasure X) (hi : MeasurePreserving f (μ : Measure X) μ) :
    ∃ ν : ProbabilityMeasure X, Ergodic f (ν : Measure X) ∧ (μ : Measure X) K ≤ (ν : Measure X) K := by
  let S := {p : ProbabilityMeasure X | p.map f = p}
  have hc : IsCompact S := (isClosed_eq (ProbabilityMeasure.continuous_map hf) continuous_id).isCompact
  have hμ : μ ∈ S := ProbabilityMeasure.toMeasure_injective hi.map_eq
  let F (p : ProbabilityMeasure X) := (p : Measure X) K
  have hu : UpperSemicontinuous F := upperSemicontinuous_iff_limsup_le.mpr (fun p =>
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (μ := p) tendsto_id hK.isClosed)
  obtain ⟨p,hp,hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨μ,hμ⟩ hc
    (hu.upperSemicontinuousOn S)
  rw [isMaxOn_iff] at hmax
  let T := S ∩ F ⁻¹' Ici (F p)
  have ht : IsCompact T := hc.inter_right (hu.isClosed_preimage (F p))
  have htp : p ∈ T := ⟨hp,show F p ≤ F p from le_rfl⟩
  have hE : Continuous (eval (X := X)) :=
    continuous_pi fun g => ProbabilityMeasure.continuous_integral g
  obtain ⟨v,hext⟩ := (ht.image hE).extremePoints_nonempty (Set.Nonempty.image eval ⟨p,htp⟩)
  obtain ⟨ν,⟨hν,hν'⟩,rfl⟩ := hext.1
  refine ⟨ν,?_,(hmax μ hμ).trans hν'⟩
  apply Ergodic.of_mem_extremePoints
  rw [mem_extremePoints_iff_left]
  have hνi : MeasurePreserving f (ν : Measure X) ν :=
    ⟨hf.measurable,congrArg ProbabilityMeasure.toMeasure hν⟩
  refine ⟨⟨hνi,inferInstance⟩,?_⟩
  rintro α ⟨hα,hα'⟩ β ⟨hβ,hβ'⟩ ⟨a,b,ha,hb,hab,he⟩
  let A : ProbabilityMeasure X := ⟨α,hα'⟩
  let B : ProbabilityMeasure X := ⟨β,hβ'⟩
  have hA : A ∈ S := ProbabilityMeasure.toMeasure_injective hα.map_eq
  have hB : B ∈ S := ProbabilityMeasure.toMeasure_injective hβ.map_eq
  have hm : F p ≤ a*F A + b*F B := by
    have hh : F p ≤ (ν : Measure X) K := hν'
    rw [← he, add_apply, smul_apply, smul_apply] at hh
    exact hh
  have hAT : A ∈ T :=
    ⟨hA,face_bound ha hab (hmax B hB) (measure_ne_top β K) hm⟩
  have hBT : B ∈ T :=
    ⟨hB,face_bound hb ((add_comm b a).trans hab) (hmax A hA) (measure_ne_top α K)
      (hm.trans_eq (add_comm _ _))⟩
  have hEq : eval A = eval ν :=
    hext.2 (mem_image_of_mem eval hAT) (mem_image_of_mem eval hBT) (eval_segment ha hb hab he)
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure (fun g => congrFun hEq g)

#print axioms ergodic_max
end Closing.Mane
