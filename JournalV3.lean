module

public import ClosingVerification
public import Lean

@[expose] public section
/-!
# A counterexample to the C² closing lemma — journal version 3

Check with Lean 4.37.1 in the accompanying project after building ClosingVerification.
The final result is JournalV3.theorem_1_1_and_corollary_1_2.
The finite-segment lemma below applies to an arbitrary compact metric space.
The exponent result is Proposition 6.6 in the journal numbering.
The earlier project calls its exponent theorem lemma_6_2_segments.

The proof uses the existing construction, the exact marked orbit segments,
the supported ergodic measure argument and the chart topology equivalence.
checks/Replay.lean inspects the dependency graph of the joint theorem.
-/
noncomputable section
open Filter Topology Function MeasureTheory Set
open scoped UniformConvergence ContDiff Closing.Mane NNReal BoundedContinuousFunction
namespace JournalV3
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option linter.concreteInstances false

section FiniteSegments
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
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


/-- Mathlib indexes the sum over the first N iterates by N - 1.
When N tends to infinity, any initial zero lengths are immaterial. -/
def segmentMeasure (f : X → X) (x : ℕ → X) (N : ℕ → ℕ) (k : ℕ) : ProbabilityMeasure X :=
  (empiricalMeasure f (x k) (N k - 1)).toProbabilityMeasure

theorem segment_average (x : ℕ → X) (N : ℕ → ℕ) (k : ℕ) (h : 1 ≤ N k) (φ : X →ᵇ ℝ) :
    (∫ y, φ y ∂(segmentMeasure f x N k : Measure X)) =
      (∑ i ∈ Finset.range (N k), φ (f^[i] (x k))) / (N k : ℝ) := by
  change (∫ y, φ y ∂empiricalMeasure f (x k) (N k - 1)) = _
  rw [integral_empiricalMeasure_eq_birkhoffaverage,
      birkhoffAverage_apply_congr_ring NNReal ℝ, Nat.sub_add_cancel h,
      birkhoffAverage,birkhoffSum,smul_eq_mul,inv_mul_eq_div]

open scoped Classical in
/-- Lemma 6.2. Every weak cluster point has the stated mass and is invariant.
The visit bound counts all times in K. The initial point may vary freely. -/
theorem lemma_6_2 (hf : Continuous f) (hK : IsCompact K) (hc : 0 < c)
    (x : ℕ → X) (N : ℕ → ℕ) (ht : Tendsto N atTop atTop)
    (hv : ∀ k, c * N k ≤
      (((Finset.range (N k)).filter fun j => f^[j] (x k) ∈ K).card : ℝ)) :
    (∀ μ : ProbabilityMeasure X, MapClusterPt μ atTop (segmentMeasure f x N) →
      MeasurePreserving f (μ : Measure X) μ ∧ ENNReal.ofReal c ≤ (μ : Measure X) K) ∧
    (∃ y ∈ K, ∃ t : ℕ → ℕ, Tendsto t atTop atTop ∧
      Tendsto (fun j => f^[t j] y) atTop (𝓝 y)) := by
  let I := fun k => (Finset.range (N k)).filter fun j => f^[j] (x k) ∈ K
  have hI (k : ℕ) : ∀ i ∈ I k, i < N k ∧ f^[i] (x k) ∈ K := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
    exact ⟨Finset.mem_range.mp h₁,h₂⟩
  refine ⟨?_, Closing.FiniteVisits.recurrence hf hK hc ?_⟩
  · intro μ hμ
    refine ⟨⟨hf.measurable, ?_⟩, ?_⟩
    · refine ext_of_forall_integral_eq_of_IsFiniteMeasure ?_
      intro g
      rw [integral_map hf.aemeasurable g.continuous.aestronglyMeasurable]
      apply ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hf hμ (g := g)
      obtain ⟨C,hC⟩ := Metric.isBounded_range_iff.mp g.isBounded_range
      apply squeeze_zero_norm' _ (show Tendsto (fun k => C / (N k : ℝ)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht))
      filter_upwards [ht.eventually (eventually_ge_atTop 1)] with k hk
      change ‖(∫ y, (g ∘ f) y ∂empiricalMeasure f (x k) (N k - 1)) -
          ∫ y, g y ∂empiricalMeasure f (x k) (N k - 1)‖ ≤ _
      rw [integral_empiricalMeasure_eq_birkhoffaverage, integral_empiricalMeasure_eq_birkhoffaverage,
        birkhoffAverage_comp_apply, birkhoffAverage_apply_congr_ring NNReal ℝ,
        birkhoffAverage_apply_congr_ring NNReal ℝ, Nat.sub_add_cancel hk,
        ← dist_eq_norm, dist_birkhoffAverage_apply_birkhoffAverage]
      gcongr
      exact hC _ _
    · obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp hμ
      refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hu hK.isClosed)
      refine le_limsup_of_frequently_le ?_
      apply Eventually.frequently
      filter_upwards [(ht.mono_left hU).eventually (eventually_ge_atTop 1)] with k hk
      change ENNReal.ofReal c ≤ empiricalMeasure f (x k) (N k - 1) K
      exact lower_bound hK (I := I k) (by rw [Nat.sub_add_cancel hk]; exact hI k)
        (by rw [Nat.sub_add_cancel hk]; exact hv k)
  · intro m
    obtain ⟨k,hk⟩ := (ht.eventually (eventually_gt_atTop m)).exists
    exact ⟨N k,x k,I k,hk,hI k,hv k⟩

#print axioms lemma_6_2
end FiniteSegments

open Closing Closing.Global Closing.Fold Closing.Fold.Exponent

theorem underlying_space :
    M = (↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ×
         ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 26)) 1)) := rfl
theorem borel_space : (inferInstance : MeasurableSpace M) = borel M := rfl
open scoped InnerProductSpace RealInnerProductSpace

abbrev T (x : M) : Submodule ℝ A :=
  (ℝ ∙ x.1.val)ᗮ.prod (ℝ ∙ x.2.val)ᗮ

/-- Growth is computed on all iterates at the original tangent vector. -/
def L (f : M → M) (x : M) (v : T x) (n : ℕ) : ℝ :=
  ‖fderiv ℝ (radial (f^[n])) (embed x) (v : A)‖

def Limit (w : ℕ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun n : ℕ => Real.log (w n) / n) atTop (𝓝 a)

def RatesAt (f : Diff) (x : M) (χ : Fin 28 → ℝ) : Prop :=
  (∃ b : Module.Basis (Fin 28) ℝ (T x), ∀ v : T x, v ≠ 0 →
    ((∀ n, 0 < L f x v n) ∧ ∃ i, b.repr v i ≠ 0 ∧
      (∀ k, b.repr v k ≠ 0 → χ k ≤ χ i) ∧ Limit (L f x v) (χ i)) ∧
    ((∀ n, 0 < L f.homeo.symm x v n) ∧ ∃ j, b.repr v j ≠ 0 ∧
      (∀ k, b.repr v k ≠ 0 → χ j ≤ χ k) ∧ Limit (L f.homeo.symm x v) (-χ j))) ∧
  ∃ E : ℝ → Submodule ℝ (T x), Module.finrank ℝ (E 0) = 1 ∧
    ∀ a, Module.finrank ℝ (E a) = (Finset.univ.filter fun i => χ i = a).card ∧
      ∀ v : T x, v ≠ 0 → (v ∈ E a ↔ Limit (L f x v) a ∧ Limit (L f.homeo.symm x v) (-a))

theorem read_rates {f : Diff} {x : M} {χ : Fin 28 → ℝ}
    (h : SignedSpectrum f x χ) : RatesAt f x χ := by
  obtain ⟨b,hb⟩ := h.1.2.1
  refine ⟨⟨b,fun v hv => ?_⟩,h.2⟩
  obtain ⟨hf,hpos,i,hi,hm,hl⟩ := hb v hv
  exact ⟨hf,hpos,i,hi,fun k hk => neg_le_neg_iff.mp (hm k hk),hl⟩

def Counts (χ : Fin 28 → ℝ) : Prop :=
  (Finset.univ.filter (fun i => χ i < 0)).card = 13 ∧
  (Finset.univ.filter (fun i => χ i = 0)).card = 1 ∧
  (Finset.univ.filter (fun i => 0 < χ i)).card = 14
open Closing.Local Closing.Local.Escape Closing.Angular Closing.Fold.Nominal
  Closing.LinkRound Closing.Unfold

def time (n : ℕ) : ℕ := (14 * 4^n - 2) / 3

theorem time_eq (n : ℕ) : time n = returnTime n := (returnTime_formula n).symm

theorem time_pos (n : ℕ) : 1 ≤ time n := by
  rw [time_eq,returnTime,gap]
  omega

def empirical (f : Diff) (x : ℕ → M) (n : ℕ) : ProbabilityMeasure M :=
  (empiricalMeasure (f : M → M) (x n) (time n - 1)).toProbabilityMeasure

section Links
variable [des : Closing.Design] [fig : Closing.OvalData]
  {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {p : Rect s}
  (u : Rows.Plan m) (hp : u.InBox p) (hb : SwitchBound d R)

def start (z : ℕ → Domain (RoundBox.box (s^4)) 1) (n : ℕ) : M :=
  readAt u (point u hp (n+1) 1 (z n))

include hb in
/-- Proposition 6.6. One common spectrum works almost everywhere for every
ergodic probability supported on a weak limit and charging the marked set. -/
theorem proposition_6_6 (z : ℕ → Domain (RoundBox.box (s^4)) 1)
    {μ ν : ProbabilityMeasure M}
    (hμ : MapClusterPt μ atTop (empirical (m.member p).stage.map (start u hp z)))
    (hν : Ergodic ((m.member p).stage.map : M → M) (ν : Measure M))
    (hs : (ν : Measure M).support ⊆ (μ : Measure M).support)
    {𝒦 : Set M} (hK : 𝒦 ⊆ (m.member p).regions.O) (hm : 0 < (ν : Measure M) 𝒦) :
    ∃ χ : Fin 28 → ℝ, Counts χ ∧
      ∀ᵐ y ∂(ν : Measure M), RatesAt (m.member p).stage.map y χ := by
  unfold empirical at hμ
  simp only [time_eq] at hμ
  obtain ⟨χ,hc,ha⟩ := lemma_6_2_segments u hp hb z hμ hν hs hK hm
  exact ⟨χ,hc,ha.mono (fun _ => read_rates)⟩

#print axioms proposition_6_6
end Links

/-- Maximizing mass on K intersected with the support gives a supported
ergodic probability, since the support is closed and forward invariant. -/
theorem supported_ergodic (f : Diff) (K : Set M) (hK : IsCompact K)
    (μ : ProbabilityMeasure M) (hi : MeasurePreserving (f : M → M) (μ : Measure M) μ)
    (hpos : 0 < (μ : Measure M) K) :
    ∃ ν : ProbabilityMeasure M, Ergodic (f : M → M) (ν : Measure M) ∧
      (ν : Measure M).support ⊆ (μ : Measure M).support ∧
      (μ : Measure M) K ≤ (ν : Measure M) K := by
  let S := (μ : Measure M).support
  have hS : IsClosed S := Measure.isClosed_support
  have hfull : ∀ᵐ x ∂(μ : Measure M), x ∈ S := Measure.support_mem_ae
  have hsub : S ⊆ (f : M → M) ⁻¹' S :=
    Measure.support_subset_of_isClosed (hS.preimage f.homeo.continuous)
      (hi.quasiMeasurePreserving.ae hfull)
  have he : (μ : Measure M) (K ∩ S) = (μ : Measure M) K := by
    apply measure_congr
    filter_upwards [hfull] with x hx
    exact ⟨fun h => h.1,fun h => ⟨h,hx⟩⟩
  obtain ⟨ν,hν,hmax⟩ := Mane.ergodic_max f.homeo.continuous (hK.inter_right hS) μ hi
  rw [he] at hmax
  have hp : 0 < (ν : Measure M) S :=
    (hpos.trans_le hmax).trans_le (measure_mono inter_subset_right)
  have hνS : S =ᵐ[(ν : Measure M)] (univ : Set M) := by
    apply (hν.ae_empty_or_univ_of_ae_le_preimage hS.measurableSet.nullMeasurableSet
      (Eventually.of_forall fun _ h => hsub h)).resolve_left
    intro ht
    exact hp.not_ge ((measure_congr ht).trans (measure_empty)).le
  refine ⟨ν,hν,Measure.support_subset_of_isClosed hS ?_,hmax.trans (measure_mono inter_subset_left)⟩
  change ∀ᵐ y ∂(ν : Measure M), y ∈ S
  filter_upwards [hνS] with y hy
  exact hy.mpr (mem_univ y)

#print axioms supported_ergodic
section Verification
variable [des : Closing.Design] [fig : Closing.OvalData]
  {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {p : Rect s}
  (u : Rows.Plan m) (hp : u.InBox p) (hb : SwitchBound d R)

include hb in
/-- The first child of the (n+2)-level link accounts for all 4^n
marked iterates used in the lower bound. -/
theorem visits (z : ℕ → Domain (RoundBox.box (s^4)) 1) (n : ℕ) :
    ∀ i ∈ marks 0 n, (m.member p).stage.map^[i] (start u hp z n) ∈ readAt u '' unitEnds := by
  obtain ⟨X,w,h,_⟩ := run_data u hp hb (n+1) 1 (z n)
  intro i hi
  have hin : i ∈ marks 0 (n+1) :=
    mem_marks_succ.mpr ⟨0,by decide,by simpa only [zero_mul,add_zero] using hi⟩
  obtain ⟨_,hK,he,_⟩ := h i hin
  exact ⟨_,hK,he.symm⟩

open scoped Classical in
include hb in
/-- The 4^n distinct marks among the first (14·4^n - 2)/3 iterates
give the strict inequality used after Lemma 6.5. -/
theorem visit_density (z : ℕ → Domain (RoundBox.box (s^4)) 1) (n : ℕ) :
    (3 : ℝ) / 14 * time n <
      (((Finset.range (time n)).filter fun j =>
        (m.member p).stage.map^[j] (start u hp z n) ∈ readAt u '' unitEnds).card : ℝ) := by
  have hs : marks 0 n ⊆ (Finset.range (time n)).filter (fun j =>
      (m.member p).stage.map^[j] (start u hp z n) ∈ readAt u '' unitEnds) := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨?_,visits u hp hb z n i hi⟩
    have h := (marks_bounds hi).2
    rw [Finset.mem_range,time_eq,returnTime,gap]
    omega
  have he : 3 * time n < 14 * (4^n : ℕ) := by
    rw [time_eq]
    have h := returnTime_eq n
    omega
  have he' : (3 : ℝ) * time n < 14 * ((4^n : ℕ) : ℝ) := by exact_mod_cast he
  have hcount := Finset.card_le_card hs
  rw [card_marks] at hcount
  exact lt_of_lt_of_le (by linarith : (3 : ℝ) / 14 * time n < ((4^n : ℕ) : ℝ))
    (by exact_mod_cast hcount)

include hp hb in
/-- Obtain both the recurrent point and the measure from these very segments. -/
theorem marked_conclusions :
    ∃ (x : M) (ν : ProbabilityMeasure M) (χ : Fin 28 → ℝ),
      Recurrent (m.member p).stage.map x ∧ x ∈ (m.member p).regions.O ∧
      Ergodic ((m.member p).stage.map : M → M) (ν : Measure M) ∧
      ENNReal.ofReal ((3 : ℝ) / 14) ≤ (ν : Measure M) (m.member p).regions.O ∧
      Counts χ ∧ ∀ᵐ y ∂(ν : Measure M), RatesAt (m.member p).stage.map y χ := by
  let g := (m.member p).stage.map
  let 𝒦 := readAt u '' unitEnds
  let z : ℕ → Domain (RoundBox.box (s^4)) 1 :=
    fun _ => ⟨_,RoundBox.box_base (pow_pos m.scale.pos 4) _⟩
  have H := coord_data u p
  have hK : IsCompact 𝒦 := H.compact.image H.cont
  have ho : 𝒦 ⊆ (m.member p).regions.O := readAt_subset u p
  have ht : Tendsto time atTop atTop := by
    simpa only [show time = returnTime from funext time_eq] using returnTime_top
  have hc : (0 : ℝ) < 3/14 := by norm_num
  obtain ⟨hweak,x,hx,hr⟩ := JournalV3.lemma_6_2 g.homeo.continuous hK hc
    (start u hp z) time ht (fun n => (visit_density u hp hb z n).le)
  obtain ⟨μ,_,hμ⟩ := isCompact_univ.exists_mapClusterPt
    (u := empirical g (start u hp z)) (f := atTop) (by simp)
  obtain ⟨hi,hm⟩ := hweak μ hμ
  have hpos := (ENNReal.ofReal_pos.mpr hc).trans_le hm
  obtain ⟨ν,hν,hs,hmax⟩ := supported_ergodic g 𝒦 hK μ hi hpos
  obtain ⟨χ,hχ,ha⟩ := proposition_6_6 u hp hb z hμ hν hs ho (hpos.trans_le hmax)
  exact ⟨x,ν,χ,hr,ho hx,hν,(hm.trans hmax).trans (measure_mono ho),hχ,ha⟩

end Verification

open Closing.Charts
open scoped Manifold
local instance : TopologicalSpace Intrinsic := intrinsicTopology

/-- The full group of C² diffeomorphisms carries the chart topology.
The inverse of the smooth map is also smooth. -/
def Main (f : Intrinsic) (x : M) (O : Set M) (V : Set Intrinsic) : Prop :=
  ContMDiff model model ∞ (f : M → M) ∧ ContMDiff model model ∞ (f.symm : M → M) ∧
  (∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (fun i => f^[n i] x) atTop (𝓝 x)) ∧
  IsOpen O ∧ x ∈ O ∧ @IsOpen Intrinsic intrinsicTopology V ∧ f ∈ V ∧
  ∀ g ∈ V, ∀ y ∈ O, ∀ n : ℕ, 0 < n → g^[n] y ≠ y

def NoApproximation (f : Intrinsic) (y : M) : Prop :=
  ¬ ∃ (g : ℕ → Intrinsic) (p : ℕ → M),
    Tendsto g atTop (@nhds Intrinsic intrinsicTopology f) ∧ Tendsto p atTop (𝓝 y) ∧
    ∀ i, ∃ n : ℕ, 0 < n ∧ (g i)^[n] (p i) = p i

/-- Theorem 1.1 and Corollary 1.2 share f and O. The list of 28 exponents
is fixed before the almost-everywhere quantifier. -/
theorem theorem_1_1_and_corollary_1_2 :
    ∃ (f : Intrinsic) (x : M) (O : Set M) (V : Set Intrinsic)
      (ν : ProbabilityMeasure M) (χ : Fin 28 → ℝ),
      Main f x O V ∧
      MeasurePreserving (f : M → M) (ν : Measure M) ν ∧
      Ergodic (f : M → M) (ν : Measure M) ∧
      ENNReal.ofReal ((3 : ℝ) / 14) ≤ (ν : Measure M) O ∧
      Counts χ ∧ ∀ᵐ y ∂(ν : Measure M),
        NoApproximation f y ∧ RatesAt (bundle.symm f) y χ := by
  let P (f : Diff) (O : Set M) :=
    ∃ (x : M) (ν : ProbabilityMeasure M) (χ : Fin 28 → ℝ),
      Recurrent f x ∧ x ∈ O ∧ Ergodic (f : M → M) (ν : Measure M) ∧
      ENNReal.ofReal ((3 : ℝ) / 14) ≤ (ν : Measure M) O ∧
      Counts χ ∧ ∀ᵐ y ∂(ν : Measure M), RatesAt f y χ
  obtain ⟨f,_,O,hf,_,ho,_,hex,x,ν,χ,hx,hxo,hν,hm,hc,ha⟩ :=
    Closing.Analytic.with_plan (P := P) (fun u hp hb => marked_conclusions u hp hb)
  obtain ⟨V,hV,hopen,hmem⟩ := mem_nhds_iff.mp hex
  obtain ⟨h₁,h₂⟩ := (smooth_iff_contMDiff f).mp hf
  have hpos := (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3/14)).trans_le hm
  have hn := Mane.ae_not_approximable hν ho hpos hex
  refine ⟨bundle f,x,O,bundle.symm ⁻¹' V,ν,χ,⟨h₁,h₂,hx,ho,hxo,
    hopen.preimage bundle_symm_continuous,hmem,fun _ hg => hV hg⟩,
    hν.toMeasurePreserving,hν,hm,hc,?_⟩
  filter_upwards [hn,ha] with y hy hr
  exact ⟨fun h => hy ((approximable_iff f y).mpr h),hr⟩

theorem theorem_1_1 : ∃ f x O V, Main f x O V := by
  obtain ⟨f,x,O,V,_,_,h,_⟩ := theorem_1_1_and_corollary_1_2
  exact ⟨f,x,O,V,h⟩

#print axioms theorem_1_1
#print axioms theorem_1_1_and_corollary_1_2

/-- The assertion about moving the periodic point immediately after Theorem 1.1. -/
theorem no_approximation_in_O {f x O V} (h : Main f x O V) {y : M} (hy : y ∈ O) :
    NoApproximation f y := by
  obtain ⟨_,_,_,ho,_,hV,hf,hex⟩ := h
  rintro ⟨g,p,hg,hp,hper⟩
  obtain ⟨i,hgi,hpi⟩ := ((hg.eventually (hV.eventually_mem hf)).and
    (hp.eventually (ho.eventually_mem hy))).exists
  obtain ⟨n,hn,he⟩ := hper i
  exact hex (g i) hgi (p i) hpi n hn he

section HigherRegularity

abbrev D (s : WithTop ℕ∞) := Diffeomorph model model M M s

/-- For 2 ≤ s ≤ ∞ use chart tests for the value and the first two
derivatives together, and for each higher derivative through order s.
Lean orders topologies by reverse inclusion of their open sets. -/
@[instance_reducible] def higherTopology (s : WithTop ℕ∞) : TopologicalSpace (D s) :=
  atlasTests (fun g : D s => (g : M → M)) ⊓
  ⨅ (k : ℕ) (_ : 3 ≤ k) (_ : (k : WithTop ℕ∞) ≤ s),
    tests (fun (i : standardCharts × standardCharts) (g : D s) =>
      overlap i.1.val i.2.val g)
      (fun i g => iteratedFDeriv ℝ k (i.2.val ∘ (g : M → M) ∘ i.1.val.symm))

def forget (s : WithTop ℕ∞) (hs : 2 ≤ s) (g : D s) : Intrinsic :=
  ⟨g.toEquiv,g.contMDiff.of_le hs,g.symm.contMDiff.of_le hs⟩

theorem forget_continuous (s : WithTop ℕ∞) (hs : 2 ≤ s) :
    @Continuous (D s) Intrinsic (higherTopology s) intrinsicTopology (forget s hs) := by
  have h : @Continuous (D s) Intrinsic (atlasTests (fun g : D s => (g : M → M)))
      intrinsicTopology (forget s hs) := by
    unfold intrinsicTopology atlasTests tests
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨i,K,W,hK,hW,rfl⟩
    exact TopologicalSpace.GenerateOpen.basic _ ⟨i,K,W,hK,hW,rfl⟩
  let _ : TopologicalSpace (D s) := higherTopology s
  constructor
  intro U hU
  have hl : higherTopology s ≤ atlasTests (fun g : D s => (g : M → M)) := inf_le_left
  let _ : TopologicalSpace (D s) := atlasTests (fun g : D s => (g : M → M))
  exact hl _ (h.isOpen_preimage U hU)

/-- The negative answer for every integer s ≥ 2 and for smooth perturbations.
Nonwandering is stated as returns of every neighborhood at arbitrarily large times. -/
theorem smale_problem_10 (s : WithTop ℕ∞) (hs : 2 ≤ s) (hu : s ≤ (∞ : WithTop ℕ∞)) :
    ∃ (f : D s) (x : M) (O : Set M) (V : Set (D s)),
      ContMDiff model model ∞ (f : M → M) ∧ ContMDiff model model ∞ (f.symm : M → M) ∧
      (∀ U ∈ 𝓝 x, ∀ N : ℕ, ∃ n > N, ∃ y ∈ U, f^[n] y ∈ U) ∧
      IsOpen O ∧ x ∈ O ∧ @IsOpen (D s) (higherTopology s) V ∧ f ∈ V ∧
      ∀ g ∈ V, ∀ y ∈ O, ∀ n : ℕ, 0 < n → g^[n] y ≠ y := by
  obtain ⟨f,x,O,V,hf,hi,⟨t,ht,hr⟩,ho,hx,hV,hmem,hex⟩ := theorem_1_1
  let _ : TopologicalSpace (D s) := higherTopology s
  let F : D s := ⟨f.toEquiv,hf.of_le hu,hi.of_le hu⟩
  refine ⟨F,x,O,forget s hs ⁻¹' V,hf,hi,?_,ho,hx,
    hV.preimage (forget_continuous s hs),hmem,fun g hg => hex (forget s hs g) hg⟩
  intro U hU N
  obtain ⟨i,hNi,hi⟩ := ((ht.eventually (eventually_gt_atTop N)).and (hr hU)).exists
  exact ⟨t i,hNi,x,mem_of_mem_nhds hU,hi⟩

#print axioms no_approximation_in_O
#print axioms smale_problem_10
end HigherRegularity

-- The full dependency traversal runs in checks/Replay.lean after kernel replay.
end JournalV3
