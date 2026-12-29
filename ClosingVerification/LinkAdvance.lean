module

public import ClosingVerification.LinkTransfer

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! A local criterion for the advance in Section 6. All supplied errors
refer to evaluations of the old links and passage cells on explicit
curves. The matching equations and the new scalar error are conclusions. -/
noncomputable section
namespace Closing.LinkRound.Data

open Filter Topology Tuning DigitsReal

variable {S U A B : Type*}
  [NormedAddCommGroup S] [NormedAddCommGroup U] [NormedSpace ℝ S] [NormedSpace ℝ U]
  [MetricSpace A] [MetricSpace B]

def frozen (d : Data S U A B) (r : ℝ) (D : Scalar) (P : Passages) (w : Inside S U) (x : ℝ) :=
  let v := track S U r D P x + w
  d.H (central S U r x) v - v

def discrepancy (d : Data S U A B) (r : ℝ) (D : Scalar) (P : Passages) (w : Inside S U) (x : ℝ) :=
  d.terminal (central S U r x) (track S U r D P x + w) - predicted r D P x

structure Certified (d : Data S U A B) (r ϱ ε : ℝ) (D : Scalar) (P : Passages) (x : ℝ) : Prop where
  round : Round r ϱ D P
  nonneg : 0 ≤ ε
  small : 65 * ε ≤ r * ϱ / 8
  bounds : d.Bounds
  old : ∀ j, ∀ y ∈ intervals r, d.scalar j y = y + D y
  cells : ∀ i : Fin 3, dist (d.H (central S U r x) (track S U r D P x) i)
    (passage r P i (d.input (central S U r x) (track S U r D P x) i).1,0,0) ≤ ε
  regular : ∀ w : Inside S U, ‖w‖ ≤ 32 * ε →
    let p := (central S U r x,track S U r D P x + w)
    d.tube ∈ 𝓝 p ∧ ContDiffAt ℝ 2 d.residualMap p ∧
      ContDiffAt ℝ 2 (Function.uncurry d.terminal) p
  variation : ∀ w : Inside S U, ‖w‖ ≤ 32 * ε →
    ‖deriv (d.frozen r D P w) x‖ ≤ ε ∧ |deriv (d.discrepancy r D P w) x| ≤ ε

variable {d : Data S U A B} {r ϱ ε x : ℝ} {D E : Scalar} {P : Passages}

theorem central_smooth (r : ℝ) : ContDiff ℝ 2 (central S U r) := by
  unfold central
  fun_prop

theorem track_diff (h : Round r ϱ D P) (hx : x ∈ intervals r) :
    DifferentiableAt ℝ (track S U r D P) x := by
  apply differentiableAt_pi.mpr
  intro i
  have hn := (h.near hx i.succ.val i.succ.isLt.le).2
  have hc := (chart_deriv r i.succ _).differentiableAt.comp x hn
  exact hc.prodMk (differentiableAt_const _)

theorem predicted_diff (h : Round r ϱ D P) (hx : x ∈ intervals r) :
    DifferentiableAt ℝ (predicted r D P) x :=
  ((h.near hx 4 le_rfl).2.const_mul _).const_add _

namespace Certified
variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ U]

theorem solve (h : d.Certified r ϱ ε D P x) (hx : x ∈ intervals r) :
    let z := central S U r x
    d.Solves z (d.solution z) ∧ dist (d.solution z) (track S U r D P x) ≤ 32 * ε ∧
      |d.next r x - (run r D P 4 x - x)| ≤ ϱ/8 := by
  let := FiniteDimensional.completeSpace ℝ S
  let := FiniteDimensional.completeSpace ℝ U
  have hc := nominal_comparison h.round hx h.old h.cells
  have hr := h.round.small.rpos
  let z := central S U r x
  let v := track S U r D P x
  have hm : Metric.closedBall v (32 * (ε + 5/4*0)) ⊆ d.domain z := by
    intro w hw
    have ht : ‖w-v‖ ≤ 32 * ε := by
      simpa only [mul_zero,add_zero,dist_eq_norm] using Metric.mem_closedBall.mp hw
    have hi := (h.regular _ ht).1
    change d.tube ∈ 𝓝 (z,v+(w-v)) at hi
    rw [add_sub_cancel] at hi
    exact (show (z,w) ∈ d.tube from mem_of_mem_nhds hi)
  obtain ⟨w,hw,hf,hd,he,_⟩ := compose hc le_rfl h.nonneg h.bounds hm hr
  have heq := h.bounds.solution_eq (show d.Solves z w from ⟨hw,hf⟩)
  rw [nominal_end h.round hx h.old,predicted_norm hr,mul_zero,add_zero] at he
  change d.Solves z (d.solution z) ∧ dist (d.solution z) v ≤ _ ∧
    |(normalize r (d.terminal z (d.solution z)) - x) - (run r D P 4 x - x)| ≤ _
  rw [heq,sub_sub_sub_cancel_right]
  refine ⟨⟨hw,hf⟩,by simpa only [mul_zero,add_zero] using! hd,he.trans ?_⟩
  rw [div_le_iff₀ hr]
  linarith [h.small,h.nonneg]

theorem slope_error (h : d.Certified r ϱ ε D P x) (hx : x ∈ intervals r) :
    let e := fun y => d.output (central S U r y) - predicted r D P y
    DifferentiableAt ℝ e x ∧ |deriv e x| ≤ 65 * ε := by
  let Z := central S U r
  let w := d.solution (Z x) - track S U r D P x
  let N := fun y => track S U r D P y + w
  let g := predicted r D P
  let e := fun y => d.output (Z y) - g y
  obtain ⟨hs,hd,_⟩ := h.solve hx
  have hw : ‖w‖ ≤ 32 * ε := by simpa only [dist_eq_norm] using hd
  have he : N x = d.solution (Z x) := add_sub_cancel _ _
  have hv : d.Solves (Z x) (N x) := he.symm ▸ hs
  obtain ⟨hi,hf,hg⟩ := h.regular w hw
  obtain ⟨hc,ht⟩ := h.bounds.smooth_output hv hi hf hg
  have hZ : DifferentiableAt ℝ Z x := (central_smooth r).differentiable (by norm_num) x
  have hN : DifferentiableAt ℝ N x := (track_diff h.round hx).add_const _
  have hG := hZ.prodMk hN
  have h₁ : DifferentiableAt ℝ e x :=
    ((hc.differentiableAt (by norm_num)).comp x hZ).sub (predicted_diff h.round hx)
  have h₂ : DifferentiableAt ℝ (fun y => d.H (Z y) (N y) - N y) x := by
    have hh := ((hf.differentiableAt (by norm_num)).comp x hG).snd.neg
    change DifferentiableAt ℝ (fun y => -(N y - d.H (Z y) (N y))) x at hh
    simpa only [neg_sub] using hh
  have h₃ : DifferentiableAt ℝ (fun y => d.terminal (Z y) (N y) - g y) x := by
    have hh := ((hg.differentiableAt (by norm_num)).comp x hG).sub (predicted_diff h.round hx)
    exact hh
  have h₄ : ∀ᶠ y in 𝓝 x, d.Solves (Z y) (d.solution (Z y)) ∧ N y ∈ d.domain (Z y) :=
    (hZ.continuousAt.tendsto.eventually ht).and (hG.continuousAt.tendsto.eventually hi)
  have hb := h.bounds.deriv_residual he h₄ h₁ h₂ h₃
  obtain ⟨hr,ho⟩ := h.variation w hw
  refine ⟨h₁,hb.trans ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ 64 by norm_num)) ho).trans_eq
    (by ring)

theorem chain (h : d.Certified r ϱ ε D P x) (hx : x ∈ intervals r)
    (hE : E =ᶠ[𝓝 x] d.next r) :
    ChainAt r ϱ D E x (fun n => run r D P n x) (fun n => deriv (run r D P n) x) := by
  have hr := h.round.small.rpos
  apply h.round.chain hx
  · rw [hE.eq_of_nhds]
    exact (h.solve hx).2.2
  let e := fun y => d.output (central S U r y) - predicted r D P y
  obtain ⟨h₁,h₂⟩ := h.slope_error hx
  have heq : d.next r = fun y => (run r D P 4 y - y) + e y / r := by
    funext y
    unfold next e normalize predicted
    field_simp
    ring
  have hd := (((h.round.near hx 4 le_rfl).2.hasDerivAt.sub (hasDerivAt_id' x)).add
    (h₁.hasDerivAt.div_const r)).deriv
  rw [hE.deriv_eq,heq]
  change |deriv ((run r D P 4 - fun y => y) + fun y => e y / r) x - _| ≤ _
  rw [hd,add_sub_cancel_left,abs_div,abs_of_pos hr,div_le_iff₀ hr]
  linarith [h.small]

end Certified

/-- The local branches may differ from one interval to the next. -/
theorem advance [FiniteDimensional ℝ S] [FiniteDimensional ℝ U]
    (H : ∀ x ∈ intervals r, ∃ (d : Data S U A B) (P : Passages) (ε : ℝ),
      d.Certified r ϱ ε D P x ∧ E =ᶠ[𝓝 x] d.next r) :
    ∀ x ∈ intervals r, ∃ V W, ChainAt r ϱ D E x V W := by
  intro x hx
  obtain ⟨d,P,ε,h,hE⟩ := H x hx
  exact ⟨_,_,h.chain hx hE⟩

#print axioms Certified.solve
#print axioms Certified.slope_error
#print axioms advance
end Closing.LinkRound.Data

