module

public import ClosingVerification
public import Lean

@[expose] public section
/-!
Independent verification retained from the earlier 28-dimensional draft.
In this file the old label Lemma 6.2 refers to the exponent estimates.
See JournalV3.lean for the current Lemma 6.2 and Proposition 6.6.
Run via sh verify.sh in the project directory.

The checks expand the recurrence, periodic approximation, counts and
derivative limits. The last theorem also follows the specific first-child
segments through a weak limit and a supported ergodic probability. It does
not invoke the project's strengthened corollary or its window selection.
-/
noncomputable section
open Filter Topology Function MeasureTheory Set
open scoped UniformConvergence ContDiff Closing.Mane ENNReal NNReal
namespace StatementAudit
open Closing Closing.Global Closing.Fold Closing.Fold.Exponent

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option linter.concreteInstances false

theorem underlying_space :
    M = (↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ×
         ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 26)) 1)) := rfl

theorem borel_space : (inferInstance : MeasurableSpace M) = borel M := rfl

/-- Any C² homeomorphism with C² inverse, with the regularity convention
of the radial retraction, is an admissible perturbation. -/
theorem all_perturbations (h : M ≃ₜ M)
    (hf : ∀ x : M, ContDiffAt ℝ 2 (radial h) (embed x))
    (hi : ∀ x : M, ContDiffAt ℝ 2 (radial h.symm) (embed x)) :
    ∃ g : Diff, g.homeo = h := ⟨⟨h,hf,hi⟩,rfl⟩

def record (h : M ≃ₜ M) :
    C(M,M) × (M →ᵤ ((A →L[ℝ] A) × (A →L[ℝ] A →L[ℝ] A))) :=
  (⟨h,h.continuous⟩,UniformFun.ofFun fun x =>
    (fderiv ℝ (radial h) (embed x),fderiv ℝ (fderiv ℝ (radial h)) (embed x)))

/-- The topology is the one recording the maps, the inverse maps, and the
first 2 derivatives of their radial extensions uniformly on the spheres. -/
theorem topology_used : (inferInstance : TopologicalSpace Diff) =
    TopologicalSpace.induced (fun g : Diff => (record g.homeo,record g.homeo.symm))
      inferInstance := rfl

theorem c2_both_directions (f : Diff) :
    (∀ x : M, ContDiffAt ℝ 2 (radial f) (embed x)) ∧
    (∀ x : M, ContDiffAt ℝ 2 (radial f.homeo.symm) (embed x)) :=
  ⟨f.forward,f.inverse⟩

def MainConditions (f : Diff) (x : M) (O : Set M) (V : Set Diff) : Prop :=
  ((∀ y : M, ContDiffAt ℝ ∞ (radial f) (embed y)) ∧
   (∀ y : M, ContDiffAt ℝ ∞ (radial f.homeo.symm) (embed y))) ∧
  (∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (fun i => f^[n i] x) atTop (𝓝 x)) ∧
  IsOpen O ∧ x ∈ O ∧ IsOpen V ∧ f ∈ V ∧
  ∀ g ∈ V, ∀ y ∈ O, ∀ n : ℕ, 0 < n → g^[n] y ≠ y

theorem theorem_1_1 : ∃ f x O V, MainConditions f x O V :=
  Closing.Analytic.theorem_1_1_explicit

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

def NoApproximation (f : Diff) (x : M) : Prop :=
  ¬ ∃ (g : ℕ → Diff) (p : ℕ → M), Tendsto g atTop (𝓝 f) ∧ Tendsto p atTop (𝓝 x) ∧
      ∀ i : ℕ, ∃ n : ℕ, 0 < n ∧ (g i)^[n] (p i) = p i

def MeasureConclusion (f : Diff) (O : Set M) : Prop :=
  ∃ (ν : ProbabilityMeasure M) (χ : Fin 28 → ℝ),
    MeasurePreserving (f : M → M) (ν : Measure M) ν ∧
    Ergodic (f : M → M) (ν : Measure M) ∧
    ENNReal.ofReal ((3 : ℝ) / 14) ≤ (ν : Measure M) O ∧ Counts χ ∧
    ∀ᵐ x ∂(ν : Measure M), NoApproximation f x ∧ RatesAt f x χ

theorem corollary_1_2 : ∃ f x O V, MainConditions f x O V ∧ MeasureConclusion f O := by
  obtain ⟨f,x,O,V,ν,χ,hf,hx,ho,hxo,hV,hfV,hex,hν,hm,hχ,ha⟩ :=
    Closing.Analytic.corollary_1_2_strengthened
  exact ⟨f,x,O,V,⟨hf,hx,ho,hxo,hV,hfV,hex⟩,ν,χ,hν.toMeasurePreserving,hν,hm,hχ,
    ha.mono fun _ h => ⟨h.1,read_rates h.2⟩⟩

#print axioms theorem_1_1
#print axioms corollary_1_2


open scoped BoundedContinuousFunction
open Closing.Local Closing.Local.Escape Closing.Angular Closing.Fold.Nominal
  Closing.LinkRound Closing.Unfold

def time (n : ℕ) : ℕ := (14 * 4^n - 2) / 3

theorem time_eq (n : ℕ) : time n = returnTime n := (returnTime_formula n).symm

theorem time_pos (n : ℕ) : 1 ≤ time n := by
  rw [time_eq,returnTime,gap]
  omega

def empirical (f : Diff) (x : ℕ → M) (n : ℕ) : ProbabilityMeasure M :=
  (empiricalMeasure (f : M → M) (x n) (time n - 1)).toProbabilityMeasure

theorem average (f : Diff) (x : ℕ → M) (n : ℕ) (φ : M →ᵇ ℝ) :
    (∫ y, φ y ∂(empirical f x n : Measure M)) =
      (∑ i ∈ Finset.range (time n), φ (f^[i] (x n))) / (time n : ℝ) := by
  change (∫ y, φ y ∂empiricalMeasure (f : M → M) (x n) (time n - 1)) = _
  rw [integral_empiricalMeasure_eq_birkhoffaverage,
      birkhoffAverage_apply_congr_ring NNReal ℝ, Nat.sub_add_cancel (time_pos n),
      birkhoffAverage,birkhoffSum,smul_eq_mul,inv_mul_eq_div]

section Links
variable [des : Closing.Design] [fig : Closing.OvalData]
  {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {p : Rect s}
  (u : Rows.Plan m) (hp : u.InBox p) (hb : SwitchBound d R)

def start (z : ℕ → Domain (RoundBox.box (s^4)) 1) (n : ℕ) : M :=
  readAt u (point u hp (n+1) 1 (z n))

include hb in
/-- Use weak convergence of the actual sums along any subsequence.
The sequence z allows an independent input triple at every level. -/
theorem lemma_6_2 (z : ℕ → Domain (RoundBox.box (s^4)) 1)
    {μ ν : ProbabilityMeasure M} (q : ℕ → ℕ) (hq : StrictMono q)
    (hw : ∀ φ : M →ᵇ ℝ, Tendsto (fun k =>
      (∑ i ∈ Finset.range (time (q k)),
        φ ((m.member p).stage.map^[i] (start u hp z (q k)))) / (time (q k) : ℝ))
      atTop (𝓝 (∫ y, φ y ∂(μ : Measure M))))
    (hν : Ergodic ((m.member p).stage.map : M → M) (ν : Measure M))
    (hs : (ν : Measure M).support ⊆ (μ : Measure M).support)
    {𝒦 : Set M} (hK : 𝒦 ⊆ (m.member p).regions.O) (hm : 0 < (ν : Measure M) 𝒦) :
    ∃ χ : Fin 28 → ℝ,
      14 ≤ (Finset.univ.filter fun i => 0 < χ i).card ∧
      13 ≤ (Finset.univ.filter fun i => χ i < 0).card ∧
      ∀ᵐ y ∂(ν : Measure M), RatesAt (m.member p).stage.map y χ := by
  let g := (m.member p).stage.map
  have h : Tendsto ((empirical g (start u hp z)) ∘ q) atTop (𝓝 μ) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro φ
    simp only [comp_apply,average]
    exact hw φ
  have hμ := h.mapClusterPt.of_comp hq.tendsto_atTop
  unfold empirical at hμ
  simp only [time_eq] at hμ
  obtain ⟨χ,hc,ha⟩ := lemma_6_2_segments u hp hb z hμ hν hs hK hm
  exact ⟨χ,hc.2.2.ge,hc.1.ge,ha.mono (fun _ => read_rates)⟩

#print axioms lemma_6_2
end Links


/- The direct weak-limit argument below uses the same elementary
telescoping and indicator estimates as Short/FiniteRecurrence.lean.
We keep track of the particular weak limit and its support. -/

theorem invariant_of_limit (f : Diff) (x : ℕ → M) (μ : ProbabilityMeasure M)
    (hμ : MapClusterPt μ atTop (empirical f x)) :
    MeasurePreserving (f : M → M) (μ : Measure M) μ := by
  have hf := f.homeo.continuous
  have ht : Tendsto time atTop atTop := by
    simpa only [show time = returnTime from funext time_eq] using returnTime_top
  refine ⟨hf.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure ?_⟩
  intro φ
  rw [integral_map hf.aemeasurable φ.continuous.aestronglyMeasurable]
  apply ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hf hμ (g := φ)
  obtain ⟨C,hC⟩ := Metric.isBounded_range_iff.mp φ.isBounded_range
  refine squeeze_zero_norm (fun k => ?_)
    (show Tendsto (fun k => C / (time k : ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht))
  change ‖(∫ y, (φ ∘ f) y ∂empiricalMeasure (f : M → M) (x k) (time k - 1)) -
      ∫ y, φ y ∂empiricalMeasure (f : M → M) (x k) (time k - 1)‖ ≤ _
  rw [integral_empiricalMeasure_eq_birkhoffaverage,integral_empiricalMeasure_eq_birkhoffaverage,
    birkhoffAverage_comp_apply,birkhoffAverage_apply_congr_ring NNReal ℝ,
    birkhoffAverage_apply_congr_ring NNReal ℝ,Nat.sub_add_cancel (time_pos k),
    ← dist_eq_norm,dist_birkhoffAverage_apply_birkhoffAverage]
  gcongr
  exact hC _ _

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

#print axioms invariant_of_limit
#print axioms supported_ergodic


/-- If all marked times of the first child visit K, their number gives
the required mass for every weak limit of these segments. -/
theorem mass_from_marks (f : Diff) (x : ℕ → M) (K : Set M) (hK : IsCompact K)
    (hvisit : ∀ n, ∀ i ∈ marks 0 n, f^[i] (x n) ∈ K)
    (μ : ProbabilityMeasure M) (hμ : MapClusterPt μ atTop (empirical f x)) :
    ENNReal.ofReal ((3 : ℝ) / 14) ≤ (μ : Measure M) K := by
  obtain ⟨U,_,hu⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hu hK.isClosed)
  refine le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall ?_))
  intro n
  let φ : M → ℝ := K.indicator 1
  have hs : marks 0 n ⊆ Finset.range (time n) := by
    intro i hi
    have h := (marks_bounds hi).2
    rw [Finset.mem_range,time_eq,returnTime,gap]
    omega
  have ht : ((marks 0 n).card : ℝ) ≤ ∑ i ∈ Finset.range (time n), φ (f^[i] (x n)) := by
    calc
      _ = ∑ i ∈ marks 0 n, φ (f^[i] (x n)) := by
        rw [Finset.sum_congr (s₂ := marks 0 n) (g := fun _ => (1 : ℝ)) rfl
          (fun i hi => indicator_of_mem (hvisit n i hi) (1 : M → ℝ))]
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => by
        simp only [φ,Set.indicator]
        split <;> simp
  have hc : 3 * time n ≤ 14 * (4^n : ℕ) := by
    rw [time_eq]
    have h := returnTime_eq n
    omega
  have hc' : (3 : ℝ) * time n ≤ 14 * ((4^n : ℕ) : ℝ) := by exact_mod_cast hc
  rw [card_marks] at ht
  change ENNReal.ofReal (3 / 14) ≤ empiricalMeasure (f : M → M) (x n) (time n - 1) K
  rw [← ENNReal.ofReal_toReal (measure_ne_top (empiricalMeasure (f : M → M) (x n) (time n - 1)) K)]
  apply ENNReal.ofReal_le_ofReal
  change (3 : ℝ) / 14 ≤ (empiricalMeasure (f : M → M) (x n) (time n - 1)).real K
  rw [← integral_indicator_one hK.isClosed.measurableSet,
    integral_empiricalMeasure_eq_birkhoffaverage,birkhoffAverage_apply_congr_ring NNReal ℝ,
    Nat.sub_add_cancel (time_pos n),birkhoffAverage,birkhoffSum,smul_eq_mul,inv_mul_eq_div]
  have hpos : 0 < time n := time_pos n
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < time n)).mpr
  exact le_trans (by linarith : (3 : ℝ) / 14 * time n ≤ ((4^n : ℕ) : ℝ)) ht

#print axioms mass_from_marks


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

include hb in
/-- Every weak limit for these particular segments admits an ergodic
probability meeting the hypotheses of Lemma 6.2 and the mass bound. -/
theorem apply_to_limit (z : ℕ → Domain (RoundBox.box (s^4)) 1)
    (μ : ProbabilityMeasure M)
    (hμ : MapClusterPt μ atTop (empirical (m.member p).stage.map (start u hp z))) :
    ∃ (𝒦 : Set M) (ν : ProbabilityMeasure M) (χ : Fin 28 → ℝ),
      IsCompact 𝒦 ∧ 𝒦 ⊆ (m.member p).regions.O ∧
      MeasurePreserving ((m.member p).stage.map : M → M) (μ : Measure M) μ ∧
      Ergodic ((m.member p).stage.map : M → M) (ν : Measure M) ∧
      (ν : Measure M).support ⊆ (μ : Measure M).support ∧
      ENNReal.ofReal ((3 : ℝ) / 14) ≤ (μ : Measure M) 𝒦 ∧
      (μ : Measure M) 𝒦 ≤ (ν : Measure M) 𝒦 ∧ Counts χ ∧
      ∀ᵐ y ∂(ν : Measure M), RatesAt (m.member p).stage.map y χ := by
  let g := (m.member p).stage.map
  let 𝒦 := readAt u '' unitEnds
  have H := coord_data u p
  have hK : IsCompact 𝒦 := H.compact.image H.cont
  have ho : 𝒦 ⊆ (m.member p).regions.O := readAt_subset u p
  have hi := invariant_of_limit g _ μ hμ
  have hm := mass_from_marks g (start u hp z) 𝒦 hK (visits u hp hb z) μ hμ
  have hpos := (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3/14)).trans_le hm
  obtain ⟨ν,hν,hs,hmax⟩ := supported_ergodic g 𝒦 hK μ hi hpos
  unfold empirical at hμ
  simp only [time_eq] at hμ
  obtain ⟨χ,hc,ha⟩ := lemma_6_2_segments u hp hb z hμ hν hs ho (hpos.trans_le hmax)
  exact ⟨𝒦,ν,χ,hK,ho,hi,hν,hs,hm,hmax,hc,ha.mono (fun _ => read_rates)⟩

include hp hb in
theorem exact_segment_choice :
    ∃ (ν : ProbabilityMeasure M) (χ : Fin 28 → ℝ),
      Ergodic ((m.member p).stage.map : M → M) (ν : Measure M) ∧
      ENNReal.ofReal ((3 : ℝ) / 14) ≤ (ν : Measure M) (m.member p).regions.O ∧
      Counts χ ∧ ∀ᵐ y ∂(ν : Measure M), RatesAt (m.member p).stage.map y χ := by
  let z : ℕ → Domain (RoundBox.box (s^4)) 1 :=
    fun _ => ⟨_,RoundBox.box_base (pow_pos m.scale.pos 4) _⟩
  obtain ⟨μ,_,hμ⟩ := isCompact_univ.exists_mapClusterPt
    (u := empirical (m.member p).stage.map (start u hp z)) (f := atTop) (by simp)
  obtain ⟨𝒦,ν,χ,_,hsub,_,hν,_,hm,hle,hc,ha⟩ := apply_to_limit u hp hb z μ hμ
  exact ⟨ν,χ,hν,(hm.trans hle).trans (measure_mono hsub),hc,ha⟩

end Verification

/-- No construction hypotheses. Use the first-child segments and Lemma 6.2
to obtain the same joint conclusion as the archived corollary. -/
theorem via_lemma_6_2 : ∃ f x O V, MainConditions f x O V ∧ MeasureConclusion f O := by
  let P (f : Diff) (O : Set M) :=
    ∃ (ν : ProbabilityMeasure M) (χ : Fin 28 → ℝ),
      Ergodic (f : M → M) (ν : Measure M) ∧
      ENNReal.ofReal ((3 : ℝ) / 14) ≤ (ν : Measure M) O ∧
      Counts χ ∧ ∀ᵐ y ∂(ν : Measure M), RatesAt f y χ
  obtain ⟨f,x,O,hf,hx,ho,hxo,hex,ν,χ,hν,hm,hc,ha⟩ :=
    Closing.Analytic.with_plan (P := P) (fun u hp hb => exact_segment_choice u hp hb)
  obtain ⟨V,hV,hopen,hmem⟩ := mem_nhds_iff.mp hex
  have hpos := (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3/14)).trans_le hm
  exact ⟨f,x,O,V,⟨hf,hx,ho,hxo,hopen,hmem,hV⟩,ν,χ,hν.toMeasurePreserving,hν,hm,hc,
    (Mane.ae_not_approximable hν ho hpos hex).and ha⟩

#print axioms apply_to_limit
#print axioms via_lemma_6_2

-- The full dependency traversal runs in checks/Replay.lean after kernel replay.
end StatementAudit
