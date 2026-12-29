module

public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace Closing.FiniteVisits
variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-! Positive density on arbitrarily long finite segments suffices for
recurrence. Each segment is allowed its own initial point. -/

def Segments (f : X → X) (K : Set X) (c : ℝ) : Prop :=
  ∀ m : ℕ, ∃ (N : ℕ) (x : X) (I : Finset ℕ), m < N ∧
    (∀ i ∈ I, i < N ∧ f^[i] x ∈ K) ∧ c * N ≤ I.card

section
variable [MeasurableSpace X] [BorelSpace X]
  {K : Set X} {f : X → X} {c : ℝ}

private theorem lower_bound (hK : IsCompact K) {x : X} {n : ℕ} {I : Finset ℕ}
    (hI : ∀ i ∈ I, i < n+1 ∧ f^[i] x ∈ K) (hcount : c * (↑(n+1) : ℝ) ≤ I.card) :
    ENNReal.ofReal c ≤ empiricalMeasure f x n K := by
  let g : X → ℝ := K.indicator 1
  have hs : I ⊆ Finset.range (n+1) := fun i hi => Finset.mem_range.mpr (hI i hi).1
  have ht : (I.card : ℝ) ≤ ∑ i ∈ Finset.range (n+1), g (f^[i] x) := by
    calc
      (I.card : ℝ) = ∑ i ∈ I, g (f^[i] x) := by
        rw [Finset.sum_congr (s₂:=I) (g:=fun _ => (1 : ℝ)) rfl
          (fun i hi => indicator_of_mem (hI i hi).2 (1 : X → ℝ))]
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => by
        simp only [g,Set.indicator]
        split <;> simp
  rw [← ENNReal.ofReal_toReal (measure_ne_top (empiricalMeasure f x n) K)]
  apply ENNReal.ofReal_le_ofReal
  change c ≤ (empiricalMeasure f x n).real K
  rw [← integral_indicator_one hK.isClosed.measurableSet,
    integral_empiricalMeasure_eq_birkhoffaverage, birkhoffAverage_apply_congr_ring NNReal ℝ,
    birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact hcount.trans ht

/-- Every positive finite-segment visit bound passes to an invariant measure. -/
theorem invariant (hf : Continuous f) (hK : IsCompact K) (h : Segments f K c) :
    ∃ μ : ProbabilityMeasure X, MeasurePreserving f (μ : Measure X) μ ∧
      ENNReal.ofReal c ≤ (μ : Measure X) K := by
  choose N x I hN hI hc using h
  have ht : Tendsto N atTop atTop := tendsto_atTop_mono (fun k => (hN k).le) tendsto_id
  let u (k : ℕ) := (empiricalMeasure f (x k) (N k - 1)).toProbabilityMeasure
  obtain ⟨μ, -, hμ⟩ := isCompact_univ.exists_mapClusterPt (u := u) (f := atTop) (by simp)
  refine ⟨μ, ⟨hf.measurable, ?_⟩, ?_⟩
  · refine ext_of_forall_integral_eq_of_IsFiniteMeasure ?_
    intro g
    rw [integral_map hf.aemeasurable g.continuous.aestronglyMeasurable]
    apply ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hf hμ (g := g)
    obtain ⟨C,hC⟩ := Metric.isBounded_range_iff.mp g.isBounded_range
    refine squeeze_zero_norm (fun k => ?_)
      (show Tendsto (fun k => C / (N k : ℝ)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht))
    change ‖(∫ y, (g ∘ f) y ∂empiricalMeasure f (x k) (N k - 1)) -
        ∫ y, g y ∂empiricalMeasure f (x k) (N k - 1)‖ ≤ _
    rw [integral_empiricalMeasure_eq_birkhoffaverage, integral_empiricalMeasure_eq_birkhoffaverage,
      birkhoffAverage_comp_apply, birkhoffAverage_apply_congr_ring NNReal ℝ,
      birkhoffAverage_apply_congr_ring NNReal ℝ, Nat.sub_add_cancel (by have := hN k; omega),
      ← dist_eq_norm, dist_birkhoffAverage_apply_birkhoffAverage]
    gcongr
    exact hC _ _
  · obtain ⟨U,_,hu⟩ := mapClusterPt_iff_ultrafilter.mp hμ
    refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hu hK.isClosed)
    refine le_limsup_of_frequently_le ?_
    apply Eventually.frequently
    refine Eventually.of_forall fun k => ?_
    change ENNReal.ofReal c ≤ empiricalMeasure f (x k) (N k - 1) K
    have hp : 1 ≤ N k := by have := hN k; omega
    exact lower_bound hK (I := I k) (by rw [Nat.sub_add_cancel hp]; exact hI k)
      (by rw [Nat.sub_add_cancel hp]; exact hc k)

end

theorem recurrence {K : Set X} {f : X → X} {c : ℝ}
    (hf : Continuous f) (hK : IsCompact K) (hc : 0 < c) (h : Segments f K c) :
    ∃ y ∈ K, ∃ t : ℕ → ℕ, Tendsto t atTop atTop ∧
      Tendsto (fun j => f^[t j] y) atTop (𝓝 y) := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ,hinv,hm⟩ := invariant hf hK h
  have hp : (μ : Measure X) K ≠ 0 := ((ENNReal.ofReal_pos.mpr hc).trans_le hm).ne'
  obtain ⟨y,hy,hr⟩ := ((frequently_ae_mem_iff.mpr hp).and_eventually
    hinv.conservative.ae_frequently_mem_of_mem_nhds).exists
  have hn : MapClusterPt y atTop (fun i : ℕ => f^[i] y) :=
    mapClusterPt_iff_frequently.mpr hr
  obtain ⟨t,ht,hs⟩ := hn.tendsto_subseq
  exact ⟨y,hy,t,ht.tendsto_atTop,hs⟩

/-- The parameter can also vary with the length.
Use the same compact marked set for the entire family. -/
theorem family {P : Type*} [MetricSpace P] [CompactSpace P] {K : Set X} {c : ℝ}
    {F : P → X → X} (hF : Continuous (uncurry F)) (hK : IsCompact K) (hc : 0 < c)
    (h : ∀ m : ℕ, ∃ (p : P) (N : ℕ) (x : X) (I : Finset ℕ), m < N ∧
      (∀ i ∈ I, i < N ∧ (F p)^[i] x ∈ K) ∧ c * N ≤ I.card) :
    ∃ p : P, ∃ y ∈ K, ∃ t : ℕ → ℕ, Tendsto t atTop atTop ∧
      Tendsto (fun j => (F p)^[t j] y) atTop (𝓝 y) := by
  let g (z : P × X) := (z.1,F z.1 z.2)
  have hg : Continuous g := continuous_fst.prodMk hF
  have hi (p : P) (x : X) (i : ℕ) : g^[i] (p,x) = (p, (F p)^[i] x) := by
    induction i with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply']
  have hs : Segments g (univ ×ˢ K) c := by
    intro m
    obtain ⟨p,N,x,I,hm,hI,hc'⟩ := h m
    refine ⟨N,(p,x),I,hm,fun i h' => ⟨(hI i h').1,?_⟩,hc'⟩
    rw [hi]
    exact ⟨mem_univ _,(hI i h').2⟩
  obtain ⟨⟨p,y⟩,hy,t,ht,hg'⟩ := recurrence hg (isCompact_univ.prod hK) hc hs
  refine ⟨p,y,hy.2,t,ht,?_⟩
  simpa only [hi,comp_def] using ((continuous_snd.tendsto (p,y)).comp hg')

#print axioms family
#print axioms invariant
#print axioms recurrence

end Closing.FiniteVisits

