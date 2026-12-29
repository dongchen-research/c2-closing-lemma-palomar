module

public import ClosingVerification.Short.FiniteRecurrence
public import ClosingVerification.ManeErgodic

@[expose] public section
/-! Passing closed finite-window conditions from long segments to an
ergodic measure. Removing the first and last n positions costs at most
2 n visits, regardless of the starting point of a segment. -/

noncomputable section
open MeasureTheory Function Filter Set
open scoped Topology ENNReal
namespace Closing.FiniteVisits
variable {X : Type*}

/-- The marked positions satisfy every test that fits in the segment. -/
def WindowSegments (f : X → X) (K : Set X) (c : ℝ) (Good : ℕ → X → Prop) : Prop :=
  ∀ m : ℕ, ∃ (N : ℕ) (x : X) (I : Finset ℕ), m < N ∧
    (∀ i ∈ I, i < N ∧ f^[i] x ∈ K ∧
      ∀ n : ℕ, n ≤ min i (N - 1 - i) → Good n (f^[i] x)) ∧ c * N ≤ I.card

variable {K : Set X} {f : X → X} {c : ℝ} {Good : ℕ → X → Prop}

private theorem trim_windows (h : WindowSegments f K c Good) (n : ℕ) :
    Segments f (K ∩ {x | ∀ j ≤ n, Good j x}) (c - 1 / ((n : ℝ) + 1)) := by
  intro m
  obtain ⟨N,x,I,hN,hI,hc⟩ := h (max m (2 * n * (n+1)))
  obtain ⟨hm,ht⟩ := max_lt_iff.mp hN
  let D := Finset.range n ∪ Finset.Ico (N - n) N
  refine ⟨N,x,I \ D,hm,?_,?_⟩
  · intro i hi
    obtain ⟨hi',hd⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hlt,hK,hG⟩ := hI i hi'
    refine ⟨hlt,hK,fun j hj => hG j ?_⟩
    simp only [D,Finset.mem_union,Finset.mem_range,Finset.mem_Ico] at hd
    omega
  · have hd : D.card ≤ 2 * n := by
      have hu := Finset.card_union_le (Finset.range n) (Finset.Ico (N - n) N)
      rw [Finset.card_range,Nat.card_Ico] at hu
      unfold D
      omega
    have hi : I.card ≤ (I \ D).card + 2 * n :=
      Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hd _)
    have hi' : (I.card : ℝ) ≤ ((I \ D).card : ℝ) + 2 * n := by exact_mod_cast hi
    have ht' : (2 : ℝ) * n * ((n : ℝ) + 1) < N := by exact_mod_cast ht
    have he : (2 : ℝ) * n ≤ (1 / ((n : ℝ) + 1)) * N := by
      rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
      exact ht'.le
    rw [sub_mul]
    linarith

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- All closed tests hold simultaneously on a compact marked set of mass
at least c for one ergodic probability. -/
theorem ergodic_windows (hf : Continuous f) (hK : IsCompact K)
    (hG : ∀ n, IsClosed {x | Good n x}) (h : WindowSegments f K c Good) :
    ∃ ν : ProbabilityMeasure X, Ergodic f (ν : Measure X) ∧
      ENNReal.ofReal c ≤ (ν : Measure X) (K ∩ {x | ∀ n, Good n x}) := by
  let A (n : ℕ) := K ∩ {x | ∀ j ≤ n, Good j x}
  have hA (n : ℕ) : IsClosed (A n) := by
    have he : A n = K ∩ ⋂ j : ℕ, ⋂ _ : j ≤ n, {x | Good j x} := by
      ext x
      simp only [A,mem_inter_iff,mem_ofPred_eq,mem_iInter]
    rw [he]
    exact hK.isClosed.inter (isClosed_iInter fun j => isClosed_iInter fun _ => hG j)
  have hanti : Antitone A :=
    fun _ _ hle _ hx => ⟨hx.1,fun j hj => hx.2 j (hj.trans hle)⟩
  let b (n : ℕ) := ENNReal.ofReal (c - 1 / ((n : ℝ) + 1))
  have hb : Monotone b := by
    intro m n hmn
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity) (by gcongr)) c)
  have ht : Tendsto b atTop (𝓝 (ENNReal.ofReal c)) := by
    apply ENNReal.tendsto_ofReal
    simpa using (tendsto_const_nhds (x := c)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu hc using fun n => invariant hf (hA n).isCompact (trim_windows h n)
  obtain ⟨μ, -, hμ⟩ := isCompact_univ.exists_mapClusterPt (u := u) (f := atTop) (by simp)
  obtain ⟨U,hU,hlim⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  have hi : MeasurePreserving f (μ : Measure X) μ := by
    have hs := isClosed_eq (ProbabilityMeasure.continuous_map hf) continuous_id
    have he : μ.map f = μ := hs.mem_of_tendsto hlim
      (Eventually.of_forall fun i => ProbabilityMeasure.toMeasure_injective (hu i).map_eq)
    exact ⟨hf.measurable,congrArg ProbabilityMeasure.toMeasure he⟩
  have hm (n : ℕ) : b n ≤ (μ : Measure X) (A n) := by
    refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (hA n))
    refine le_limsup_of_frequently_le ?_
    apply Eventually.frequently
    apply Eventually.filter_mono hU
    filter_upwards [eventually_ge_atTop n] with j hj
    exact (hb hj).trans ((hc j).trans (measure_mono (hanti hj)))
  have he : K ∩ {x | ∀ n, Good n x} = ⋂ n, A n := by
    ext x
    exact ⟨fun hx => mem_iInter.mpr fun n => ⟨hx.1,fun j _ => hx.2 j⟩,
      fun hx => ⟨(mem_iInter.mp hx 0).1,fun n => (mem_iInter.mp hx n).2 n le_rfl⟩⟩
  rw [he]
  obtain ⟨ν,hν,hbound⟩ := Mane.ergodic_max hf (isClosed_iInter hA).isCompact μ hi
  refine ⟨ν,hν,le_trans ?_ hbound⟩
  exact le_of_tendsto_of_tendsto ht (tendsto_measure_iInter_atTop
    (fun n => (hA n).measurableSet.nullMeasurableSet) hanti ⟨0,measure_ne_top _ _⟩)
    (Eventually.of_forall hm)

#print axioms ergodic_windows
end Closing.FiniteVisits

