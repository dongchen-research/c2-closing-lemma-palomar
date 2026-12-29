module

public import ClosingVerification.PassageSums
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section
/-! A second variation chain rule in operator norm. -/
namespace Closing.Passage
noncomputable section
open ContinuousLinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def j1 (f : E → F) (x : E) := ‖fderiv ℝ f x‖
def j2 (f : E → F) (x : E) := ‖fderiv ℝ (fderiv ℝ f) x‖

theorem j1_nonneg (f : E → F) (x : E) : 0 ≤ j1 f x := norm_nonneg _
theorem j2_nonneg (f : E → F) (x : E) : 0 ≤ j2 f x := norm_nonneg (fderiv ℝ (fderiv ℝ f) x)

variable {f g : E → F} {h : F → G}

theorem df (hf : ContDiff ℝ 2 f) : Differentiable ℝ f := hf.differentiable (by norm_num)
theorem ddf (hf : ContDiff ℝ 2 f) : Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

theorem j1_comp (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f) (x : E) :
    j1 (h ∘ f) x ≤ j1 h (f x) * j1 f x := by
  unfold j1
  rw [fderiv_comp x (df hh _) (df hf _)]
  exact opNorm_comp_le _ _

theorem j2_comp (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f) (x : E) :
    j2 (h ∘ f) x ≤ j1 h (f x)*j2 f x + j2 h (f x)*(j1 f x)^2 := by
  have he : fderiv ℝ (h ∘ f) = fun y =>
      (fderiv ℝ h ∘ f) y ∘L fderiv ℝ f y :=
    funext fun y => fderiv_comp y (df hh _) (df hf _)
  unfold j1 j2
  rw [he,fderiv_clm_comp ((ddf hh).comp (df hf) x) (ddf hf x),
    fderiv_comp x (ddf hh _) (df hf _)]
  apply opNorm_le_bound _ (by positivity)
  intro v
  change ‖(fderiv ℝ h (f x)) ∘L (fderiv ℝ (fderiv ℝ f) x v) +
    (fderiv ℝ (fderiv ℝ h) (f x) (fderiv ℝ f x v)) ∘L (fderiv ℝ f x)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  apply add_le_add
  · refine (opNorm_comp_le _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
  · refine (opNorm_comp_le _ _).trans ?_
    have hn := (le_opNorm (fderiv ℝ (fderiv ℝ h) (f x)) (fderiv ℝ f x v)).trans
      (mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans ?_
    apply le_of_eq
    ring

theorem j1_add (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    j1 (f+g) x ≤ j1 f x + j1 g x := by
  unfold j1
  rw [fderiv_add (df hf x) (df hg x)]
  exact norm_add_le _ _

theorem j2_add (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    j2 (f+g) x ≤ j2 f x + j2 g x := by
  have he : fderiv ℝ (f+g) = fderiv ℝ f + fderiv ℝ g :=
    funext fun y => fderiv_add (df hf y) (df hg y)
  unfold j2
  rw [he,fderiv_add (ddf hf x) (ddf hg x)]
  exact norm_add_le (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ g) x)

theorem j1_sub (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    j1 (f-g) x ≤ j1 f x + j1 g x := by
  unfold j1
  rw [fderiv_sub (df hf x) (df hg x)]
  exact norm_sub_le _ _

theorem j2_sub (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    j2 (f-g) x ≤ j2 f x + j2 g x := by
  have he : fderiv ℝ (f-g) = fderiv ℝ f - fderiv ℝ g :=
    funext fun y => fderiv_sub (df hf y) (df hg y)
  unfold j2
  rw [he,fderiv_sub (ddf hf x) (ddf hg x)]
  exact norm_sub_le (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ g) x)

@[simp] theorem j1_linear (A : E →L[ℝ] F) (x : E) : j1 A x = ‖A‖ := by
  rw [j1,A.fderiv]

@[simp] theorem j2_linear (A : E →L[ℝ] F) (x : E) : j2 A x = 0 := by
  have he : fderiv ℝ A = fun _ => A := funext fun _ => A.fderiv
  rw [j2,he,fderiv_const_apply]
  exact norm_zero (E := E →L[ℝ] E →L[ℝ] F)

theorem j1_left (A : F →L[ℝ] G) (hf : ContDiff ℝ 2 f) (x : E) :
    j1 (A ∘ f) x ≤ ‖A‖ * j1 f x := by simpa using j1_comp A.contDiff hf x

theorem j2_left (A : F →L[ℝ] G) (hf : ContDiff ℝ 2 f) (x : E) :
    j2 (A ∘ f) x ≤ ‖A‖ * j2 f x := by simpa using j2_comp A.contDiff hf x

#print axioms j2_comp
end
end Closing.Passage

