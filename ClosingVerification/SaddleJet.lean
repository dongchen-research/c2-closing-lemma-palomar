module

public import ClosingVerification.SaddlePassage
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Operator norm estimates for positions and the first two Fréchet
derivatives. We keep the quadratic forcing term only at order two. -/
noncomputable section
namespace Closing.Saddle
open scoped NNReal
open ContinuousLinearMap

inductive Order | pos | first | second

variable {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

def size (j : Order) (f : E → F) (x : E) : ℝ :=
  match j with
  | .pos => ‖f x‖
  | .first => ‖fderiv ℝ f x‖
  | .second => ‖fderiv ℝ (fderiv ℝ f) x‖

def forcing (j : Order) (f : E → F) (x : E) : ℝ :=
  match j with
  | .second => ‖fderiv ℝ f x‖^2
  | _ => 0

theorem size_nonneg (j : Order) (f : E → F) (x : E) : 0 ≤ size j f x := by
  cases j <;> unfold size <;> positivity

theorem forcing_nonneg (j : Order) (f : E → F) (x : E) : 0 ≤ forcing j f x := by
  cases j <;> simp [forcing]

variable {f : E → F} {g : F → G} {u : E → F}

private theorem d1 (hf : ContDiff ℝ 2 f) : Differentiable ℝ f :=
  hf.differentiable (by norm_num)

private theorem d2 (hf : ContDiff ℝ 2 f) : Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

theorem size_add (j : Order) (x : E) (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u) :
    size j (f+u) x ≤ size j f x + size j u x := by
  have he : fderiv ℝ (f + u) = fderiv ℝ f + fderiv ℝ u :=
    funext fun z => fderiv_add (d1 hf z) (d1 hu z)
  cases j with
  | pos => exact norm_add_le _ _
  | first => simp only [size,he,Pi.add_apply]; exact norm_add_le _ _
  | second =>
    simp only [size,he,fderiv_add (d2 hf x) (d2 hu x)]
    exact norm_add_le (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ u) x)

theorem size_sub (j : Order) (x : E) (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u) :
    size j (f-u) x ≤ size j f x + size j u x := by
  have he : fderiv ℝ (f - u) = fderiv ℝ f - fderiv ℝ u :=
    funext fun z => fderiv_sub (d1 hf z) (d1 hu z)
  cases j with
  | pos => exact norm_sub_le _ _
  | first => simp only [size,he,Pi.sub_apply]; exact norm_sub_le _ _
  | second =>
    simp only [size,he,fderiv_sub (d2 hf x) (d2 hu x)]
    exact norm_sub_le (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ u) x)

theorem size_comp (j : Order) (x : E) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hg0 : g 0 = 0) {a : ℝ≥0} {ε : ℝ} (hd : ∀ y, ‖fderiv ℝ g y‖ ≤ a)
    (hdd : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ ε) :
    size j (g ∘ f) x ≤ a * size j f x + ε * forcing j f x := by
  have he : fderiv ℝ (g ∘ f) = fun z => (fderiv ℝ g (f z)).comp (fderiv ℝ f z) :=
    funext fun z => fderiv_comp z (d1 hg _) (d1 hf _)
  cases j with
  | pos =>
    have hl : LipschitzWith a g := lipschitzWith_of_nnNorm_fderiv_le (d1 hg) hd
    simpa [size,forcing,hg0] using hl.dist_le_mul (f x) 0
  | first =>
    simp only [size,forcing,he,mul_zero,add_zero]
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _))
  | second =>
    have hh := fderiv_clm_comp (((d2 hg).comp (d1 hf)) x) (d2 hf x)
    change fderiv ℝ (fun z => (fderiv ℝ g (f z)).comp (fderiv ℝ f z)) x = _ at hh
    simp only [size,forcing,he,hh,fderiv_comp x (d2 hg (f x)) (d1 hf x),Function.comp_apply]
    apply (norm_add_le ((compL ℝ E F G) (fderiv ℝ g (f x)) ∘L fderiv ℝ (fderiv ℝ f) x)
      ((compL ℝ E F G).flip (fderiv ℝ f x) ∘L fderiv ℝ (fderiv ℝ g) (f x) ∘L fderiv ℝ f x)).trans
    refine add_le_add ((opNorm_comp_le _ _).trans ?_) ((opNorm_comp_le _ _).trans ?_)
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply opNorm_le_bound _ a.coe_nonneg
      intro T
      exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _))
    · have hu : ‖(compL ℝ E F G).flip (fderiv ℝ f x)‖ ≤ ‖fderiv ℝ f x‖ := by
        apply opNorm_le_bound _ (norm_nonneg _)
        intro T
        exact (opNorm_comp_le T _).trans_eq (mul_comm _ _)
      have hv := (opNorm_comp_le (fderiv ℝ (fderiv ℝ g) (f x)) (fderiv ℝ f x)).trans
        (mul_le_mul_of_nonneg_right (hdd _) (norm_nonneg _))
      exact (mul_le_mul hu hv (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)

theorem size_linear (j : Order) (x : E) (hf : ContDiff ℝ 2 f)
    (L : F →L[ℝ] G) {a : ℝ≥0} (hL : ‖L‖ ≤ a) :
    size j (L ∘ f) x ≤ a * size j f x := by
  have hd : fderiv ℝ L = Function.const F L := funext fun _ => L.fderiv
  have hdd (y : F) : ‖fderiv ℝ (fderiv ℝ L) y‖ ≤ 0 := by
    rw [hd,fderiv_const]
    exact le_of_eq (@norm_zero (F →L[ℝ] F →L[ℝ] G) _)
  simpa only [zero_mul,add_zero] using size_comp j x hf L.contDiff (map_zero L)
    (a := a) (fun y => by rw [L.fderiv]; exact hL) hdd

theorem size_pair (j : Order) (x : E) {v : E → G} (hf : ContDiff ℝ 2 f) (hv : ContDiff ℝ 2 v) :
    size j (fun y => (f y,v y)) x ≤ size j f x + size j v x := by
  let L := inl ℝ F G
  let R := inr ℝ F G
  have he : (fun y => (f y,v y)) = (L ∘ f) + (R ∘ v) := by
    ext <;> simp [L,R]
  have hl : ‖L‖ ≤ ((1:ℝ≥0):ℝ) := by
    apply opNorm_le_bound _ (by norm_num)
    intro y
    simp [L,Prod.norm_def]
  have hr : ‖R‖ ≤ ((1:ℝ≥0):ℝ) := by
    apply opNorm_le_bound _ (by norm_num)
    intro y
    simp [R,Prod.norm_def]
  rw [he]
  apply (size_add j x (L.contDiff.comp hf) (R.contDiff.comp hv)).trans
  simpa using add_le_add (size_linear j x hf L hl) (size_linear j x hv R hr)

#print axioms size_comp
end Closing.Saddle

