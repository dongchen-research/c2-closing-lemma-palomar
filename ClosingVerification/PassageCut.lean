module

public import ClosingVerification.RegroupErrors
public import ClosingVerification.PassageDecay

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Cut off the *nonlinear* part after the coordinates have been chosen.
Its derivative is zero at the origin. Multiplication by a scalar cutoff
preserves each homogeneous coordinate vanishing condition. -/
noncomputable section
namespace Closing.Saddle
open Filter Topology Set Metric Function Passage
open scoped NNReal ContDiff
set_option maxHeartbeats 1500000
variable {P E F : Type} [TopologicalSpace P] {p : P}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Errors.remainder {f : E → F} {ε : ℝ≥0} {t : ℝ}
    (h : Errors f ε) (h₀ : f 0 = 0) (ht : ε ≤ t) :
    Remainder f t := by
  refine ⟨h.smooth,?_,fun x => (h.first x).trans ht,fun x => (h.second x).trans ht⟩
  intro x
  have hs := (show Convex ℝ (Set.univ : Set E) from convex_univ).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => Passage.df h.smooth y) (fun y _ => (h.first y).trans ht)
    (mem_univ 0) (mem_univ x)
  simpa [h₀] using hs

variable [FiniteDimensional ℝ E]

theorem passage_cut {f : P → E → F} {A : E →L[ℝ] F}
    (h : RegularAt p f) (ha : f p = A) {t L : ℝ} (ht : 0 < t) (hl : 0 < L) :
    ∃ χ : E → ℝ, (∀ x, ‖x‖ ≤ L → χ x = 1) ∧
      ∀ᶠ q in 𝓝 p, f q 0 = 0 →
        let R := fun x => χ x • (f q x - fderiv ℝ (f q) 0 x)
        Remainder R t ∧ fderiv ℝ R 0 = 0 := by
  let K := closedBall (0:E) L
  obtain ⟨W,hW,hi,hs,hK⟩ := exists_open_between_and_isCompact_closure
    (isCompact_closedBall (0:E) L) isOpen_univ (subset_univ _)
  obtain ⟨χ,hχ,_,hw,hk⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    hW (show IsClosed K from isClosed_closedBall) hi
  let R (q : P) (x : E) := χ x • (f q x - fderiv ℝ (f q) 0 x)
  have hR : RegularAt p R :=
    ((RegularAt.const hχ).pair (h.sub (RegularAt.linear h.jet))).post
      (g := fun w : ℝ × F => w.1 • w.2) (contDiff_fst.smul contDiff_snd)
  have h₀ : R p = 0 := by
    funext x
    simp only [R,ha,A.fderiv,sub_self,smul_zero,Pi.zero_apply]
  obtain ⟨ε,he,_,hb⟩ := compact_errors hR h₀ hK (by
    intro q x hx
    have hn : χ x = 0 := notMem_support.mp (by rw [hw]; exact fun h => hx (subset_closure h))
    simp [R,hn])
  have hc : ∀ x, ‖x‖ ≤ L → χ x = 1 := fun x hx => (hk x).mp (by simpa [K] using hx)
  have ht' : ContinuousAt (fun q => (q,(0:E))) p :=
    continuousAt_id.prodMk_nhds continuousAt_const
  refine ⟨χ,hc,?_⟩
  filter_upwards [he.eventually (gt_mem_nhds ht),hb,ht'.eventually (h 0).smooth]
    with q hq hg hd hz
  refine ⟨hg.remainder (by simp [R,hz]) hq.le,?_⟩
  have hh : R q =ᶠ[𝓝 0] fun x => f q x - fderiv ℝ (f q) 0 x := by
    filter_upwards [closedBall_mem_nhds (0:E) hl] with x hx
    simp [R,hc x (by simpa using hx)]
  have hf : DifferentiableAt ℝ (f q) 0 := Center.first_diff hd
  exact hh.fderiv_eq.trans ((hf.hasFDerivAt.sub
    (fderiv ℝ (f q) 0).hasFDerivAt).fderiv.trans (sub_self _))

#print axioms passage_cut
end Closing.Saddle
