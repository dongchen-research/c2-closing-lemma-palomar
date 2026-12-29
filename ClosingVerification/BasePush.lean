module

public import ClosingVerification.LocalBase
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
noncomputable section
open scoped ContDiff Manifold
open Filter Topology Set Real
namespace Closing.Fold

def ramp (x : ℝ) := smoothTransition x
@[fun_prop] theorem ramp_smooth : ContDiff ℝ ∞ ramp := smoothTransition.contDiff
theorem ramp0 {x : ℝ} (h : x ≤ 0) : ramp x = 0 := smoothTransition.zero_of_nonpos h
theorem ramp1 {x : ℝ} (h : 1 ≤ x) : ramp x = 1 := smoothTransition.one_of_one_le h
theorem ramp_bounds (x : ℝ) : 0 ≤ ramp x ∧ ramp x ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

def sgn (x : ℝ) := 2*ramp (4*x+1/2)-1
@[fun_prop] theorem sgn_smooth : ContDiff ℝ ∞ sgn := by unfold sgn; fun_prop
theorem sgn_mono : Monotone sgn := by
  intro x y h
  have h' : ramp (4*x+1/2) ≤ ramp (4*y+1/2) := smoothTransition.monotone (by linarith)
  unfold sgn
  linarith
theorem sgn_left {x : ℝ} (hx : x ≤ -1/8) : sgn x = -1 := by
  unfold sgn
  rw [ramp0 (by linarith)]
  ring
theorem sgn_right {x : ℝ} (hx : 1/8 ≤ x) : sgn x = 1 := by
  unfold sgn
  rw [ramp1 (by linarith)]
  ring
theorem sgn_bound (x : ℝ) : -1 ≤ sgn x ∧ sgn x ≤ 1 := by
  unfold sgn
  obtain ⟨a,b⟩ := ramp_bounds (4*x+1/2)
  constructor <;> linarith

def push (a x : ℝ) : ℝ := x+a*sgn x
theorem push_mono {a : ℝ} (ha : 0 ≤ a) : StrictMono (push a) :=
  fun _ _ h => add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (sgn_mono h.le) ha)

theorem push_onto {a : ℝ} (ha : 0 ≤ a) : Function.Surjective (push a) := by
  intro y
  have hc : Continuous (push a) := by
    unfold push
    exact continuous_id.add (continuous_const.mul sgn_smooth.continuous)
  have hv : y ∈ Icc (push a (y-a)) (push a (y+a)) := by
    unfold push
    constructor
    · linarith [mul_le_mul_of_nonneg_left (sgn_bound (y-a)).2 ha]
    · linarith [mul_le_mul_of_nonneg_left (sgn_bound (y+a)).1 ha]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by linarith : y-a ≤ y+a) hc.continuousOn hv
  exact ⟨x,hx⟩

def pull (a : ℝ) := Function.invFun (push a)
theorem pull_push {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : pull a (push a x) = x :=
  Function.leftInverse_invFun (push_mono ha).injective x
theorem push_pull {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : push a (pull a x) = x :=
  Function.rightInverse_invFun (push_onto ha) x

@[simp] theorem push_zero (x : ℝ) : push 0 x = x := by simp [push]
@[simp] theorem pull_zero (x : ℝ) : pull 0 x = x := by simpa using pull_push le_rfl x

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a q : E → ℝ}

omit [CompleteSpace E] in
theorem smooth_push (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun z => push (a z) (q z)) :=
  hq.add (ha.mul (sgn_smooth.comp hq))

theorem smooth_pull (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q) (hb : ∀ z, 0 ≤ a z) :
    ContDiff ℝ ∞ (fun z => pull (a z) (q z)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let x := pull (a z) (q z)
  let H (p : E × ℝ) := push (a p.1) p.2 - q p.1
  have hc : ContDiffAt ℝ ∞ H (z,x) :=
    ((smooth_push (ha.comp contDiff_fst) contDiff_snd).sub (hq.comp contDiff_fst)).contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h0 : H (z,x) = 0 := sub_eq_zero.mpr (push_pull (hb z) (q z))
  have hi : (fderiv ℝ H (z,x) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    have h₁ := (hc.differentiableAt hn).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z x)
    have h₂ := ((hasDerivAt_id' x).add
      (((sgn_smooth.differentiable hn) x).hasDerivAt.const_mul (a z))).sub_const (q z)
    rw [h₁.unique h₂.hasFDerivAt]
    let d := 1 + a z * deriv sgn x
    let T := ContinuousLinearMap.toSpanSingleton ℝ d
    have hd : 0 < d := add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (hb z) sgn_mono.deriv_nonneg)
    have hi : Function.Injective T := fun _ _ h => mul_right_cancel₀ hd.ne' h
    have hs : Function.Surjective T := fun b => ⟨b/d,div_mul_cancel₀ b hd.ne'⟩
    exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hs),rfl⟩
  refine (hc.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually_apply_implicitFunction hn hi] with y hy
  apply (push_mono (hb y)).injective
  rw [push_pull (hb y)]
  exact (sub_eq_zero.mp (hy.trans h0)).symm

#print axioms smooth_pull
end Closing.Fold

