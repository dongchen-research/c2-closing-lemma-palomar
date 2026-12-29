module

public import ClosingVerification.BasePush

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! A folded strip with two exactly horizontal legs. The first shear
separates the two sides. A quarter turn and a second smooth shear
produce the new longitudinal variable. A monotone inverse then
places the legs at their prescribed transverse heights. -/
noncomputable section
open scoped ContDiff Manifold
open Filter Topology Set Real
namespace Closing.Fold

def pre (y : ℝ) := (1/8-y)*ramp (40*(1/8-y))
def post (x : ℝ) := (x+17/8)*ramp (8*(x+17/8))
def drift (x : ℝ) := ramp (2*(x-13/4))/2-1/4
def roundAbs (x : ℝ) := 3/4 + (x-3/4)*ramp (4*x-2) + (-x-3/4)*ramp (-4*x-2)
@[fun_prop] theorem pre_smooth : ContDiff ℝ ∞ pre := by unfold pre; fun_prop
@[fun_prop] theorem post_smooth : ContDiff ℝ ∞ post := by unfold post; fun_prop
@[fun_prop] theorem drift_smooth : ContDiff ℝ ∞ drift := by unfold drift; fun_prop
@[fun_prop] theorem round_smooth : ContDiff ℝ ∞ roundAbs := by unfold roundAbs; fun_prop

variable {x y : ℝ}
theorem pre_pos (y : ℝ) : 0 ≤ pre y := by
  unfold pre
  rcases le_total 0 (1/8-y) with h|h
  · exact mul_nonneg h (ramp_bounds _).1
  rw [ramp0 (by linarith),mul_zero]
theorem post_pos (x : ℝ) : 0 ≤ post x := by
  unfold post
  rcases le_total 0 (x+17/8) with h|h
  · exact mul_nonneg h (ramp_bounds _).1
  rw [ramp0 (by linarith),mul_zero]
theorem pre_eq (h : y ≤ 1/10) : pre y = 1/8-y := by unfold pre; rw [ramp1 (by linarith),mul_one]
theorem post_eq (h : -2 ≤ x) : post x = x+17/8 := by unfold post; rw [ramp1 (by linarith),mul_one]
theorem drift_P (h : x ≤ 13/4) : drift x = -1/4 := by
  unfold drift; rw [ramp0 (by linarith)]; ring
theorem drift_Q (h : 15/4 ≤ x) : drift x = 1/4 := by
  unfold drift; rw [ramp1 (by linarith)]; ring

theorem round_neg (x : ℝ) : roundAbs (-x) = roundAbs x := by
  unfold roundAbs
  rw [neg_neg,mul_neg,← neg_mul,neg_mul_neg]
  ring
theorem round_large (h : 3/4 ≤ x) : roundAbs x = x := by
  unfold roundAbs
  rw [ramp1 (by linarith),ramp0 (by linarith)]; ring
theorem round_bounds (x : ℝ) :
    1/2 ≤ roundAbs x ∧ |x| ≤ roundAbs x ∧ roundAbs x ≤ max (3/4) |x| := by
  have hh : roundAbs |x| = roundAbs x := by rcases le_total 0 x with h|h; rw [abs_of_nonneg h]; rw [abs_of_nonpos h,round_neg]
  rw [← hh]
  rcases le_total (3/4) |x| with h|h
  · rw [round_large h]
    exact ⟨by linarith,le_rfl,le_max_right _ _⟩
  have ha := abs_nonneg x
  unfold roundAbs
  rw [max_eq_left h,ramp0 (show -4*|x|-2 ≤ 0 by linarith),mul_zero,add_zero]
  rcases le_total |x| (1/2) with h'|h'
  · rw [ramp0 (by linarith),mul_zero,add_zero]
    exact ⟨by norm_num,h,le_rfl⟩
  obtain ⟨h₁,h₂⟩ := ramp_bounds (4*|x|-2)
  have hn : |x|-3/4 ≤ 0 := by linarith
  have ha' := mul_nonpos_of_nonpos_of_nonneg hn h₁
  have hb := mul_le_mul_of_nonpos_left h₂ hn
  exact ⟨by linarith,by linarith,by linarith⟩

def out (p y : ℝ) := y + roundAbs (push (pre y) p) - 19/8
def height (p y : ℝ) := pull (post (out p y)) (-push (pre y) p) + drift (out p y)

variable {p : ℝ}
theorem upper (hp : p ≤ -3/4) (hy : |y| ≤ 1/10) :
    out p y = -p-9/4 ∧ height p y = 1/4-y+drift (out p y) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hy
  have h : push (pre y) p = p - (1/8-y) := by
    rw [push,sgn_left (by linarith),pre_eq hr]; ring
  have ho : out p y = -p-9/4 := by
    rw [out,h,← round_neg,round_large (by linarith)]
    ring
  refine ⟨ho,?_⟩
  have he : -push (pre y) p = push (post (out p y)) (1/4-y) := by
    rw [h,ho,post_eq (by linarith),push,sgn_right (by linarith)]
    ring
  rw [height,he,pull_push (post_pos _)]

theorem lower (hp : 3/4 ≤ p) (hy : |y| ≤ 1/10) :
    out p y = p-9/4 ∧ height p y = -1/4+y+drift (out p y) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hy
  have h : push (pre y) p = p + (1/8-y) := by
    rw [push,sgn_right (by linarith),pre_eq hr]; ring
  have ho : out p y = p-9/4 := by
    rw [out,h,round_large (by linarith)]
    ring
  refine ⟨ho,?_⟩
  have he : -push (pre y) p = push (post (out p y)) (-1/4+y) := by
    rw [h,ho,post_eq (by linarith),push,sgn_left (by linarith)]
    ring
  rw [height,he,pull_push (post_pos _)]

theorem out_low (p : ℝ) (hy : |y| ≤ 1/10) : -2 ≤ out p y := by
  unfold out
  linarith [(round_bounds (push (pre y) p)).1,(abs_le.mp hy).1]

theorem height_bound (p : ℝ) (hy : |y| ≤ 1/10) : |height p y| < 1 := by
  let a := post (out p y)
  let u := push (pre y) p
  have hr := (round_bounds u).2.1
  have hd : |u| ≤ a+3/8 := by
    unfold a
    rw [post_eq (out_low _ hy)]
    change |u| ≤ y + roundAbs u - 19/8 + 17/8 + 3/8
    linarith [(abs_le.mp hy).1]
  have hm : StrictMono (push a) := push_mono (post_pos _)
  have hv : -3/8 ≤ pull a (-u) ∧ pull a (-u) ≤ 3/8 := by
    rw [← hm.le_iff_le (a := -3/8),← hm.le_iff_le (b := 3/8),push_pull (post_pos _)]
    rw [push,sgn_left (by norm_num),push,sgn_right (by norm_num)]
    constructor <;> linarith [(abs_le.mp hd).1,(abs_le.mp hd).2]
  obtain ⟨h₁,h₂⟩ := ramp_bounds (2*(out p y-13/4))
  change |pull a (-u) + (ramp (2*(out p y-13/4))/2-1/4)| < 1
  exact abs_lt.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩

theorem turn (hp : |p| ≤ 1) (hy : |y| ≤ 1/10) : out p y ∈ Ioo (-3) 0 := by
  refine ⟨lt_of_lt_of_le (by norm_num) (out_low _ hy),?_⟩
  have hx : |push (pre y) p| ≤ 5/4 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (pre_pos _)]
    have ht := mul_le_of_le_one_right (pre_pos y) (abs_le.mpr (sgn_bound p))
    rw [pre_eq (abs_le.mp hy).2] at ht ⊢
    linarith [(abs_le.mp hy).1]
  have hz := (round_bounds (push (pre y) p)).2.2.trans
    (max_le (by norm_num : (3:ℝ)/4 ≤ 5/4) hx)
  unfold out
  linarith [(abs_le.mp hy).2]

#print axioms upper
#print axioms lower
#print axioms height_bound
#print axioms turn
end Closing.Fold

