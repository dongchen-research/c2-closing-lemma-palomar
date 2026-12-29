module
public import Mathlib.Analysis.Calculus.Deriv.Comp

public import ClosingVerification.TuningAffine
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! The scalar chain of Section 6 in the four interval coordinates.
The old-link Hessian is only used on individual intervals. The passage
bounds are only used within distance 4r of a digit center. -/
noncomputable section
namespace Closing.Tuning

open DigitsReal Set

def chart (r : ℝ) (i : Fin 4) (u : ℝ) := center r i + r * width i * u

def kick (r : ℝ) (D : Scalar) (i : Fin 4) (u : ℝ) :=
  u + D (chart r i u) / (r * width i)

abbrev Passages := Fin 4 → Scalar

/-- Local input bounds in normalized coordinates. P 3 is the identity. -/
structure Round (r ϱ : ℝ) (D : Scalar) (P : Passages) : Prop where
  small : Small r ϱ
  ratio : 1101 * ϱ ≤ r^2 / 100
  box : jet D ∈ parameterBox ϱ
  tangent : Tangent r ϱ D
  smooth : ∀ y ∈ intervals r, DifferentiableAt ℝ D y
  curvature : ∃ M : ℝ, 0 ≤ M ∧ M * (4*r) ≤ ϱ/1000 ∧
    ∀ y ∈ intervals r, DifferentiableAt ℝ (deriv D) y ∧ |deriv (deriv D) y| ≤ M
  arc : ∀ i e : Fin 4, ∀ v, |v - center r e| ≤ 4*r →
    DifferentiableAt ℝ (P i) v ∧ |P i v - v| ≤ ϱ/1000 ∧ |deriv (P i) v - 1| ≤ ϱ/1000
  last : P 3 = id

variable {r ϱ x u : ℝ} {D E : Scalar} {P : Passages}

theorem width_bounds (i : Fin 4) : 1 ≤ width i ∧ width i ≤ 11/10 := by
  exact ⟨DigitsReal.width_ge i,by linarith [DigitsReal.width_le i]⟩

theorem chart_deriv (r : ℝ) (i : Fin 4) (u : ℝ) :
    HasDerivAt (chart r i) (r * width i) u := by
  simpa only [mul_one] using! ((hasDerivAt_id' u).const_mul (r * width i)).const_add (center r i)

private theorem chart_mem (r : ℝ) (i : Fin 4) {u : ℝ} (hu : |u| ≤ 2) :
    chart r i u ∈ intervals r := ⟨i,u,by linarith,rfl⟩

namespace Round

theorem alpha (h : Round r ϱ D P) (i : Fin 4) : |α r D i| ≤ r/100 := by
  have hr := h.small.rpos
  have hw := (width_bounds i).1
  have hw' : 0 < width i := by linarith
  have h₀ : |D 0| ≤ 1000*ϱ := abs_le.mpr ⟨h.box.1.1,h.box.2.1⟩
  have h₁ : |deriv D 0| ≤ 100*ϱ := abs_le.mpr ⟨h.box.1.2,h.box.2.2⟩
  have hm : |deriv D 0 * center r i| ≤ 100*ϱ*1 := by
    rw [abs_mul]
    exact mul_le_mul h₁ (center_abs hr h.small.rbound i) (abs_nonneg _) ((abs_nonneg _).trans h₁)
  have hc := (h.tangent _ (center_mem r i)).1
  rw [abs_le] at hc hm h₀
  rw [α,abs_div,abs_of_pos (mul_pos hr hw'),div_le_iff₀ (mul_pos hr hw'),abs_le]
  constructor <;> linarith [h.ratio,mul_le_mul_of_nonneg_left hw (sq_nonneg r)]

theorem kick_deriv (h : Round r ϱ D P) (i : Fin 4) (hu : |u| ≤ 2) :
    HasDerivAt (kick r D i) (1 + deriv D (chart r i u)) u ∧
    |deriv D (chart r i u) - γ r D i| ≤ ϱ/1000 := by
  have hr := h.small.rpos
  have hw : 0 < width i := by linarith [(width_bounds i).1]
  have hc := chart_deriv r i
  constructor
  · have hd := (h.smooth _ (chart_mem r i hu)).hasDerivAt.comp u (hc u)
    simpa only [mul_div_cancel_right₀ _ (mul_pos hr hw).ne'] using!
      (hasDerivAt_id' u).add (hd.div_const (r * width i))
  obtain ⟨M,hM,hM',hcur⟩ := h.curvature
  have hg (w : ℝ) (hw' : w ∈ Icc (-2:ℝ) 2) :
      HasDerivAt (deriv D ∘ chart r i) (deriv (deriv D) (chart r i w) * (r * width i)) w :=
    (hcur _ (chart_mem r i (abs_le.mpr hw'))).1.hasDerivAt.comp w (hc w)
  have hb (w : ℝ) (hw' : w ∈ Icc (-2:ℝ) 2) :
      ‖deriv (deriv D ∘ chart r i) w‖ ≤ M * (r * width i) := by
    rw [(hg w hw').deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hr hw)]
    exact mul_le_mul_of_nonneg_right (hcur _ (chart_mem r i (abs_le.mpr hw'))).2 (by positivity)
  have hv := (convex_Icc (𝕜 := ℝ) (-2:ℝ) 2).norm_image_sub_le_of_norm_deriv_le
    (fun w hw' => (hg w hw').differentiableAt) hb (show (0:ℝ) ∈ Icc (-2:ℝ) 2 by norm_num)
    (show u ∈ Icc (-2:ℝ) 2 from abs_le.mp hu)
  have hzero : chart r i 0 = center r i := by simp [chart]
  simp only [Function.comp_apply,hzero,sub_zero,Real.norm_eq_abs] at hv
  apply hv.trans
  rw [mul_assoc]
  apply le_trans _ hM'
  apply mul_le_mul_of_nonneg_left _ hM
  have := mul_le_mul_of_nonneg_left (width_bounds i).2 hr.le
  linarith [mul_le_mul_of_nonneg_left hu (mul_pos hr hw).le]

theorem kick_value (h : Round r ϱ D P) (i : Fin 4) (hu : |u| ≤ 2) :
    |kick r D i u - u - α r D i - γ r D i * u| ≤ ϱ/500 := by
  let g : Scalar := fun w => kick r D i w - w - γ r D i * w
  have hg (w : ℝ) (hw : w ∈ Icc (-2:ℝ) 2) :
      HasDerivAt g (deriv D (chart r i w) - γ r D i) w := by
    have hk := (h.kick_deriv i (abs_le.mpr hw)).1
    simpa using! (hk.sub (hasDerivAt_id' w)).sub ((hasDerivAt_id' w).const_mul (γ r D i))
  have hb (w : ℝ) (hw : w ∈ Icc (-2:ℝ) 2) : ‖deriv g w‖ ≤ ϱ/1000 := by
    rw [(hg w hw).deriv,Real.norm_eq_abs]
    exact (h.kick_deriv i (abs_le.mpr hw)).2
  have hv := (convex_Icc (𝕜 := ℝ) (-2:ℝ) 2).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hg w hw).differentiableAt) hb (show (0:ℝ) ∈ Icc (-2:ℝ) 2 by norm_num)
    (show u ∈ Icc (-2:ℝ) 2 from abs_le.mp hu)
  have hz : g 0 = α r D i := by simp [g,kick,chart,α]
  rw [hz,Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at hv
  rw [sub_right_comm]
  exact hv.trans (by linarith [mul_le_mul_of_nonneg_left hu h.small.pos.le])

end Round

def stage (r : ℝ) (D : Scalar) (P : Passages) (i : Fin 4) : Scalar :=
  P i ∘ kick r D i

def run (r : ℝ) (D : Scalar) (P : Passages) : ℕ → Scalar
  | 0 => id
  | n+1 => if hn : n < 4 then stage r D P ⟨n,hn⟩ ∘ run r D P n else run r D P n

theorem run_next (r : ℝ) (D : Scalar) (P : Passages) (i : Fin 4) :
    run r D P (i.val+1) = stage r D P i ∘ run r D P i.val := by
  rw [run,dite_eq_left i.isLt]

namespace Round

private theorem kick_move (h : Round r ϱ D P) (i : Fin 4) (hu : |u| ≤ 2) :
    |kick r D i u - u| ≤ r/50 := by
  have ha := h.alpha i
  have hg := (coefficients h.small h.box h.tangent i).2
  have hp := h.kick_value i hu
  have hgu : |γ r D i * u| ≤ 101*ϱ*2 := by
    rw [abs_mul]
    exact mul_le_mul hg hu (abs_nonneg _) ((abs_nonneg _).trans hg)
  simp only [abs_le] at hgu ha hp ⊢
  constructor <;> linarith [h.small.ratio,h.small.rpos]

private theorem stage_at (h : Round r ϱ D P) (i e : Fin 4) (hn : |u - center r e| ≤ 3*r) :
    |stage r D P i u - u| ≤ r/20 ∧
    |stage r D P i u - u - α r D i - γ r D i * u| ≤ ϱ/100 ∧
    DifferentiableAt ℝ (stage r D P i) u ∧
    |deriv (stage r D P i) u - (1 + γ r D i)| ≤ ϱ/100 := by
  have hs := h.small
  have hu : |u| ≤ 2 := by
    have hc := center_abs hs.rpos hs.rbound e
    rw [abs_le] at hc hn ⊢
    constructor <;> linarith [hs.rbound]
  have hm := h.kick_move i hu
  have hv : |kick r D i u - center r e| ≤ 4*r := by
    rw [abs_le] at hm hn ⊢
    constructor <;> linarith [hs.rpos]
  obtain ⟨ha,hb,hc⟩ := h.arc i e _ hv
  obtain ⟨hd,hg⟩ := h.kick_deriv i hu
  have hv' := h.kick_value i hu
  have hp := ha.hasDerivAt.comp u hd
  have he : |1 + deriv D (chart r i u)| ≤ 2 := by
    have hh := (coefficients hs h.box h.tangent i).2
    rw [abs_le] at hh hg ⊢
    constructor <;> linarith [hs.bound]
  have ht : |(deriv (P i) (kick r D i u) - 1) * (1 + deriv D (chart r i u))| ≤ ϱ/1000*2 := by
    rw [abs_mul]
    exact mul_le_mul hc he (abs_nonneg _) ((abs_nonneg _).trans hc)
  unfold stage
  rw [Function.comp_apply,hp.deriv]
  refine ⟨?_,?_,hp.differentiableAt,?_⟩
  · rw [abs_le] at hm hb ⊢
    constructor <;> linarith only [hm,hb,hs.rpos,hs.ratio]
  · rw [abs_le] at hv' hb ⊢
    constructor <;> linarith only [hv',hb,hs.pos]
  · rw [abs_le] at ht hg ⊢
    constructor <;> linarith only [ht,hg,hs.pos]

theorem near (h : Round r ϱ D P) (hx : x ∈ intervals r) (n : ℕ) (hn : n ≤ 4) :
    (∃ e : Fin 4, |run r D P n x - center r e| ≤ (5/2+(n:ℝ)/20)*r) ∧
    DifferentiableAt ℝ (run r D P n) x := by
  induction n with
  | zero =>
    obtain ⟨e,w,hw,rfl⟩ := hx
    refine ⟨⟨e,?_⟩,differentiableAt_id⟩
    have hr := h.small.rpos
    have hwp : 0 < width e := by linarith [(width_bounds e).1]
    simp only [run,id_eq,add_sub_cancel_left,abs_mul,abs_of_pos hr,abs_of_pos hwp,Nat.cast_zero]
    have hh := mul_le_mul_of_nonneg_left (width_bounds e).2 hr.le
    linarith [mul_le_mul_of_nonneg_left hw (mul_pos hr hwp).le]
  | succ n ih =>
    obtain ⟨⟨e,he⟩,hd⟩ := ih (by omega)
    have hm := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 4 by exact_mod_cast (show n ≤ 4 by omega))
      h.small.rpos.le
    let i : Fin 4 := ⟨n,hn⟩
    obtain ⟨ht,_,hf,_⟩ := h.stage_at (u := run r D P n x) i e (by linarith [h.small.rpos])
    rw [run,dite_eq_left (show n < 4 from hn),Function.comp_apply]
    refine ⟨⟨e,?_⟩,hf.comp x hd⟩
    change |stage r D P i (run r D P n x) - center r e| ≤ _
    simp only [abs_le,Nat.cast_succ] at he ht ⊢
    constructor <;> linarith only [he,ht]

theorem inside (h : Round r ϱ D P) (hx : x ∈ intervals r) (i : Fin 4) :
    ∃ e : Fin 4, |run r D P i.val x - center r e| ≤ 3*r := by
  obtain ⟨e,he⟩ := (h.near hx i.val i.isLt.le).1
  have hm := mul_le_mul_of_nonneg_right (show (i.val:ℝ) ≤ 4 by exact_mod_cast i.isLt.le)
    h.small.rpos.le
  exact ⟨e, by linarith [h.small.rpos]⟩

theorem old_input (h : Round r ϱ D P) (hx : x ∈ intervals r) (i : Fin 4) :
    chart r i (run r D P i.val x) ∈ intervals r := by
  obtain ⟨e,he⟩ := h.inside hx i
  have hc := center_abs h.small.rpos h.small.rbound e
  apply chart_mem
  rw [abs_le] at he hc ⊢
  constructor <;> linarith [h.small.rbound]

/-- The two output comparison bounds are the only inputs involving the
matched solution. All intermediate points and slopes are computed. -/
theorem chain (h : Round r ϱ D P) (hx : x ∈ intervals r)
    (hout : |E x - (run r D P 4 x - x)| ≤ ϱ/8)
    (hder : |deriv E x - (deriv (run r D P 4) x - 1)| ≤ ϱ/8) :
    ChainAt r ϱ D E x (fun n => run r D P n x) (fun n => deriv (run r D P n) x) := by
  refine ⟨rfl, (hasDerivAt_id x).deriv,?_,?_,hout,hder⟩
  · intro i
    obtain ⟨e,he⟩ := h.inside hx i
    rw [run_next r D P i,Function.comp_apply]
    exact (h.stage_at i e he).2.1
  · intro i
    obtain ⟨e,he⟩ := h.inside hx i
    obtain ⟨hd,hb⟩ := (h.stage_at i e he).2.2
    have hc := (h.near hx i.val i.isLt.le).2
    rw [run_next r D P i,(hd.hasDerivAt.comp x hc.hasDerivAt).deriv,← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

end Round
#print axioms Round.chain
end Closing.Tuning

