module

public import ClosingVerification.LinkImplicit
public import ClosingVerification.LinkNominal

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Passing from the scalar chain to a matched link. The residual of a
translated nominal chain gives both a value and a derivative estimate.
One never needs to assume bounds on derivatives of the unknown solution. -/
noncomputable section
namespace Closing.LinkRound.Data
open Filter Topology
open Tuning DigitsReal

variable {S U A B : Type*}
  [NormedAddCommGroup S] [NormedAddCommGroup U] [NormedSpace ℝ S] [NormedSpace ℝ U]
  [MetricSpace A] [MetricSpace B]

def terminal (d : Data S U A B) (z : Triple S U) (w : Inside S U) :=
  d.F 3 (arg z w 3)

def output (d : Data S U A B) (z : Triple S U) :=
  d.terminal z (d.solution z)

variable {d : Data S U A B} {z : Triple S U} {w v : Inside S U}

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem Bounds.terminal_dist (h : d.Bounds) (hw : w ∈ d.domain z) (hv : v ∈ d.domain z) :
    dist (d.terminal z w) (d.terminal z v) ≤ 2 * dist w v := by
  have hm := arg_le z z w v 3
  rw [dist_self,max_eq_right dist_nonneg] at hm
  have ha := hm
  rw [Prod.dist_eq,max_le_iff] at ha
  exact (h.old 3 _ (hw.1 3) _ (hv.1 3)).1.trans
    (by linarith [ha.1,dist_nonneg (x := w) (y := v)])

theorem Bounds.terminal_residual (h : d.Bounds) (hw : d.Solves z (d.solution z))
    (hv : v ∈ d.domain z) :
    dist (d.output z) (d.terminal z v) ≤ 64 * dist (d.H z v) v :=
  (h.terminal_dist hw.1 hv).trans (by linarith [(h.rows z).residual hw.1 hv hw.2])

variable {x : ℝ}

theorem Bounds.deriv_residual (h : d.Bounds) {Z : ℝ → Triple S U} {N : ℝ → Inside S U}
    {g : Scalar} (hv : N x = d.solution (Z x))
    (hs : ∀ᶠ y in 𝓝 x, d.Solves (Z y) (d.solution (Z y)) ∧ N y ∈ d.domain (Z y))
    (ha : DifferentiableAt ℝ (fun y => d.output (Z y) - g y) x)
    (hb : DifferentiableAt ℝ (fun y => d.H (Z y) (N y) - N y) x)
    (hc : DifferentiableAt ℝ (fun y => d.terminal (Z y) (N y) - g y) x) :
    |deriv (fun y => d.output (Z y) - g y) x| ≤
    64 * ‖deriv (fun y => d.H (Z y) (N y) - N y) x‖ +
      |deriv (fun y => d.terminal (Z y) (N y) - g y) x| := by
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  refine variation ha.hasDerivAt hb.hasDerivAt hc.hasDerivAt ?_
  filter_upwards [hs] with y hy
  apply (dist_triangle _ (d.terminal (Z y) (N y) - g y) _).trans
  rw [hv,hs.self_of_nhds.1.2,sub_self,dist_zero_right,← dist_eq_norm,dist_sub_right]
  exact add_le_add (h.terminal_residual hy.1 hy.2) le_rfl

variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ U]

theorem Bounds.smooth_output (h : d.Bounds) (hw : d.Solves z w)
    (hi : d.tube ∈ 𝓝 (z,w)) (hf : ContDiffAt ℝ 2 d.residualMap (z,w))
    (hg : ContDiffAt ℝ 2 (Function.uncurry d.terminal) (z,w)) :
    ContDiffAt ℝ 2 d.output z ∧ ∀ᶠ t in 𝓝 z, d.Solves t (d.solution t) := by
  obtain ⟨hs,ht⟩ := h.smooth_solution hw hi hf
  have hm : ContDiffAt ℝ 2 (Function.uncurry d.terminal) (z,d.solution z) := by
    rw [h.solution_eq hw]
    exact hg
  have ha := hm.comp z (contDiffAt_id.prodMk hs)
  exact ⟨ha,ht⟩



/-- The four scalar inputs in the original coordinates. -/
def inputs (r : ℝ) (D : Scalar) (P : Passages) (x : ℝ) (i : Fin 4) : ℝ :=
  chart r i (run r D P i.val x)

def predicted (r : ℝ) (D : Scalar) (P : Passages) (x : ℝ) :=
  1 - r + r * run r D P 4 x

def central (S U : Type*) [Zero S] [Zero U] (r x : ℝ) : Triple S U := (r * x, 0, 0)

def track (S U : Type*) [Zero S] [Zero U] (r : ℝ) (D : Scalar) (P : Passages) (x : ℝ) :=
  nominal S U (inputs r D P x)

def passage (r : ℝ) (P : Passages) (i : Fin 3) (w : ℝ) :=
  chart r i.succ (P i.castSucc ((w - center r i.castSucc) / (r * width i.castSucc)))

def next (d : Data S U A B) (r x : ℝ) :=
  normalize r (d.output (central S U r x)) - x

variable {r ϱ ε : ℝ} {D E : Scalar} {P : Passages}

omit [NormedSpace ℝ S] [NormedSpace ℝ U] [MetricSpace A] [MetricSpace B]
  [FiniteDimensional ℝ S] [FiniteDimensional ℝ U] in
theorem nominal_arg (r : ℝ) (D : Scalar) (P : Passages) (x : ℝ) (i : Fin 4) :
    arg (central S U r x) (track S U r D P x) i = (inputs r D P x i,0,0) := by
  fin_cases i
  · simp [arg, central, track, nominal, inputs, chart, center, digit, width, run]
  · rfl
  · rfl
  · rfl

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ U] [NormedSpace ℝ S] [NormedSpace ℝ U] [MetricSpace A] [MetricSpace B] in
theorem nominal_step (h : Round r ϱ D P) (hx : x ∈ intervals r)
    (ho : ∀ j, ∀ y ∈ intervals r, d.scalar j y = y + D y) (i : Fin 3) :
    inputs r D P x i.succ = passage r P i (d.scalar i.castSucc (inputs r D P x i.castSucc)) := by
  have hw : 0 < width i.castSucc := by linarith [(width_bounds i.castSucc).1]
  have hr := h.small.rpos
  rw [ho _ (inputs r D P x i.castSucc) (h.old_input hx _)]
  unfold inputs passage
  rw [show i.succ.val = i.castSucc.val+1 from rfl,run_next r D P i.castSucc]
  simp only [Function.comp_apply,stage,kick]
  congr 2
  rw [add_sub_right_comm,chart,add_sub_cancel_left,add_div]
  field_simp

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ U] [NormedSpace ℝ S] [NormedSpace ℝ U] [MetricSpace A] [MetricSpace B] in
theorem nominal_end (h : Round r ϱ D P) (hx : x ∈ intervals r)
    (ho : ∀ j, ∀ y ∈ intervals r, d.scalar j y = y + D y) :
    d.scalar 3 (inputs r D P x 3) = predicted r D P x := by
  have hr := h.small.rpos
  rw [ho _ (inputs r D P x 3) (h.old_input hx _),predicted,
    show run r D P 4 = stage r D P 3 ∘ run r D P 3 from run_next r D P 3]
  simp only [Function.comp_apply,stage,h.last,id_eq,kick,inputs,chart,center]
  norm_num [digit,width]
  field_simp
  ring

theorem predicted_norm (hr : 0 < r) (D : Scalar) (P : Passages) (x : ℝ) :
    normalize r (predicted r D P x) = run r D P 4 x := by
  unfold normalize predicted
  field_simp
  ring

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ U] [NormedSpace ℝ S] [NormedSpace ℝ U] [MetricSpace A] [MetricSpace B] in
theorem nominal_comparison (h : Round r ϱ D P) (hx : x ∈ intervals r)
    (ho : ∀ j, ∀ y ∈ intervals r, d.scalar j y = y + D y)
    (hc : ∀ i : Fin 3, dist (d.H (central S U r x) (track S U r D P x) i)
      (passage r P i (d.input (central S U r x) (track S U r D P x) i).1,0,0) ≤ ε) :
    d.Comparison (central S U r x) (inputs r D P x) (passage r P) 0 ε := by
  refine ⟨?_,nominal_step h hx ho,?_,?_,hc⟩
  · simp [inputs,chart,center,digit,width,run,central]
  · intro j
    change dist (d.F j (arg (central S U r x) (track S U r D P x) j)) _ ≤ _
    rw [nominal_arg,scalar,dist_self]
  · intro i
    have he : (d.input (central S U r x) (track S U r D P x) i).1 =
        d.scalar i.castSucc (inputs r D P x i.castSucc) := by
      simp only [input,nominal_arg,scalar]
    unfold track at he
    rw [he,dist_self,dist_self,mul_zero]

#print axioms Bounds.deriv_residual
#print axioms nominal_comparison
end Closing.LinkRound.Data

