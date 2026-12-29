module

public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Pointwise ergodic theorem for a real observable on an ergodic probability space.
For an observable of negative mean the sums have an upper bound almost everywhere.
This follows by applying the maximal ergodic theorem to the invariant event on which
the sums are unbounded above. -/

noncomputable section
open MeasureTheory Function Filter Set
open scoped Topology
namespace Closing.MET

variable {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] {u : X → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem upper_bound (hf : Ergodic f μ) (hu : Measurable u) (hi : Integrable u μ)
    (hn : (∫ x, u x ∂μ) < 0) :
    ∀ᵐ x ∂μ, ∃ m : ℕ, ∀ n : ℕ, birkhoffSum f u n x ≤ (m : ℝ) := by
  let S := {x | ∀ m : ℕ, ∃ n : ℕ, (m : ℝ) < birkhoffSum f u n x}
  have hS : MeasurableSet S := by
    have he : S = ⋂ m : ℕ, ⋃ n : ℕ, {x | (m : ℝ) < birkhoffSum f u n x} := by
      ext x
      simp only [S, mem_ofPred_eq, mem_iInter, mem_iUnion]
    rw [he]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (measurable_birkhoffSum hf.measurable hu)
  have hinv : f ⁻¹' S = S := by
    ext x
    change (∀ m : ℕ, ∃ n : ℕ, (m : ℝ) < birkhoffSum f u n (f x)) ↔
      (∀ m : ℕ, ∃ n : ℕ, (m : ℝ) < birkhoffSum f u n x)
    constructor
    · intro h m
      obtain ⟨k,hk⟩ := exists_nat_gt ((m : ℝ) - u x)
      obtain ⟨n,hn'⟩ := h k
      exact ⟨n+1, by rw [birkhoffSum_succ_apply']; linarith⟩
    · intro h m
      obtain ⟨k,hk⟩ := exists_nat_gt ((m : ℝ) + u x)
      obtain ⟨n,hn'⟩ := h k
      cases n with
      | zero => simp only [birkhoffSum_zero_apply] at hn'; exact False.elim (not_lt_of_ge (Nat.cast_nonneg _) hn')
      | succ n => rw [birkhoffSum_succ_apply'] at hn'; exact ⟨n,by linarith⟩
  rcases hf.toPreErgodic.ae_mem_or_ae_notMem hS.nullMeasurableSet
    (by rw [hinv]) with h|h
  · have ht : ∀ᵐ x ∂μ, x ∈ {x | 0 < birkhoffSumSup f u x} := by
      filter_upwards [h] with x hx
      obtain ⟨n,hn'⟩ := hx 0
      exact lt_iSup_iff.mpr ⟨n,EReal.coe_pos.mpr (by simpa only [Nat.cast_zero] using hn')⟩
    have hw := setIntegral_birkhoffSumSup_nonneg μ hf.toMeasurePreserving hi
    rw [Measure.restrict_eq_self_of_ae_mem ht] at hw
    exact False.elim (hn.not_ge hw)
  · filter_upwards [h] with x hx
    change ¬∀ m : ℕ, ∃ n : ℕ, (m : ℝ) < birkhoffSum f u n x at hx
    push Not at hx
    exact hx

private theorem upper_mean (hf : Ergodic f μ) (hu : Measurable u) (hi : Integrable u μ) :
    ∀ᵐ x ∂μ, ∀ a : ℝ, (∫ y, u y ∂μ) < a →
      ∀ᶠ n : ℕ in atTop, birkhoffSum f u n x / n < a := by
  have hb : ∀ᵐ x ∂μ, ∀ q : ℚ, (∫ y, u y ∂μ) < (q : ℝ) →
      ∃ m : ℕ, ∀ n : ℕ, birkhoffSum f (u - fun _ => (q : ℝ)) n x ≤ (m : ℝ) := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : (∫ y, u y ∂μ) < (q : ℝ)
    · have hneg : (∫ y, u y - (q : ℝ) ∂μ) < 0 := by
        rw [integral_sub hi (integrable_const _)]
        simpa using sub_neg.mpr hq
      exact (upper_bound hf (hu.sub measurable_const) (hi.sub (integrable_const _)) hneg).mono
        fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [hb] with x hx a ha
  obtain ⟨q,hq,hqa⟩ := exists_rat_btwn ha
  obtain ⟨m,hm⟩ := hx q hq
  have hlim : Tendsto (fun n : ℕ => (m : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.mpr hqa)),eventually_gt_atTop (0:ℕ)] with n h hn
  have hn' : 0 < (n : ℝ) := by positivity
  have hmn := hm n
  rw [birkhoffSum_sub_apply, birkhoffSum_const, Pi.smul_apply, nsmul_eq_mul] at hmn
  exact (div_lt_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hn').mp h])

theorem ergodic_average (hf : Ergodic f μ) (hu : Measurable u) (hi : Integrable u μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => birkhoffSum f u n x / n) atTop (𝓝 (∫ y, u y ∂μ)) := by
  filter_upwards [upper_mean hf hu hi, upper_mean hf hu.neg hi.neg] with x hx hx'
  refine tendsto_order.mpr ⟨?_, hx⟩
  intro a ha
  have hneg : (∫ y, (-u) y ∂μ) < -a := by
    simpa only [Pi.neg_apply,integral_neg,neg_lt_neg_iff] using ha
  filter_upwards [hx' _ hneg] with n hn
  simpa only [birkhoffSum_neg_apply, neg_div, neg_lt_neg_iff] using hn

#print axioms ergodic_average
end Closing.MET
