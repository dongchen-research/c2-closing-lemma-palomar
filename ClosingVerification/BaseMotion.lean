module

public import ClosingVerification.BaseShape
public import ClosingVerification.BaseSpeedDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
noncomputable section
open scoped Manifold ContDiff
open Filter Topology Set Real
namespace Closing.Fold
abbrev X := ℝ × ℝ × ℝ

structure Motion where
  f : ℝ → X ≃ₘ[ℝ] X
  smooth : ContDiff ℝ ∞ (fun z : ℝ × X => f z.1 z.2)
  start : ∀ x, f 0 x = x

def Motion.next (P Q : Motion) : Motion where
  f t := (P.f t).trans (Q.f t)
  smooth := Q.smooth.comp (contDiff_fst.prodMk P.smooth)
  start x := by change Q.f 0 (P.f 0 x) = x; rw [P.start,Q.start]

def Motion.mkPath (g h : ℝ → X → X)
    (hl : ∀ t, Function.LeftInverse (h t) (g t)) (hr : ∀ t, Function.RightInverse (h t) (g t))
    (hg : ContDiff ℝ ∞ (fun p : ℝ × X => g p.1 p.2))
    (hh : ContDiff ℝ ∞ (fun p : ℝ × X => h p.1 p.2)) (h₀ : ∀ x, g 0 x = x) : Motion where
  f t := ⟨⟨g t,h t,hl t,hr t⟩,
    contMDiff_iff_contDiff.mpr (hg.comp (contDiff_const.prodMk contDiff_id)),
    contMDiff_iff_contDiff.mpr (hh.comp (contDiff_const.prodMk contDiff_id))⟩
  smooth := hg
  start := h₀

@[simp] theorem Motion.apply (g h : ℝ → X → X) (hl hr hg hh h₀) (t : ℝ) (x : X) :
    (Motion.mkPath g h hl hr hg hh h₀).f t x = g t x := rfl

def spreadX : Motion := by
  refine Motion.mkPath
    (fun t x => (push (t^2*pre x.2.1) x.1,x.2))
    (fun t x => (pull (t^2*pre x.2.1) x.1,x.2)) ?_ ?_ ?_ ?_ ?_
  · intro t x
    simp only [pull_push (mul_nonneg (sq_nonneg t) (pre_pos x.2.1)),Prod.mk.eta]
  · intro t x
    simp only [push_pull (mul_nonneg (sq_nonneg t) (pre_pos x.2.1)),Prod.mk.eta]
  · exact (smooth_push (by fun_prop) (by fun_prop)).prodMk (by fun_prop)
  · exact (smooth_pull (by fun_prop) (by fun_prop)
      (fun z => mul_nonneg (sq_nonneg _) (pre_pos _))).prodMk (by fun_prop)
  · intro x; simp

def squeezeY : Motion := by
  refine Motion.mkPath
    (fun t x => (x.1,pull (t^2*post x.1) x.2.1,x.2.2))
    (fun t x => (x.1,push (t^2*post x.1) x.2.1,x.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro t x
    simp only [push_pull (mul_nonneg (sq_nonneg t) (post_pos x.1)),Prod.mk.eta]
  · intro t x
    simp only [pull_push (mul_nonneg (sq_nonneg t) (post_pos x.1)),Prod.mk.eta]
  · refine ContDiff.prodMk (by fun_prop) (ContDiff.prodMk ?_ (by fun_prop))
    exact smooth_pull (by fun_prop) (by fun_prop) (fun _ => mul_nonneg (sq_nonneg _) (post_pos _))
  · refine ContDiff.prodMk (by fun_prop) (ContDiff.prodMk ?_ (by fun_prop))
    exact smooth_push (by fun_prop) (by fun_prop)
  · intro x; simp

def turnMap (a : ℝ) (x : X) : X :=
  (cos a*x.1 + sin a*x.2.1,cos a*x.2.1 - sin a*x.1,x.2.2)

theorem turn_inv (a : ℝ) (x : X) : turnMap (-a) (turnMap a x) = x := by
  simp only [turnMap,cos_neg,sin_neg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · dsimp only; linear_combination x.1 * sin_sq_add_cos_sq a
  · dsimp only; linear_combination x.2.1 * sin_sq_add_cos_sq a

def spin : Motion := by
  refine Motion.mkPath (fun t => turnMap (t*(π/2))) (fun t => turnMap (-(t*(π/2))))
    (fun _ _ => turn_inv _ _) ?_ ?_ ?_ ?_
  · intro t x
    simpa only [neg_neg] using turn_inv (-(t*(π/2))) x
  · unfold turnMap; fun_prop
  · unfold turnMap; fun_prop
  · intro x; simp [turnMap]

def bend : Motion := by
  refine Motion.mkPath
    (fun t x => (x.1+t*(roundAbs (-x.2.1)-19/8),x.2))
    (fun t x => (x.1-t*(roundAbs (-x.2.1)-19/8),x.2))
    (by intro t x; simp) (by intro t x; simp) (by fun_prop) (by fun_prop) (by intro x; simp)

def finish : Motion := by
  refine Motion.mkPath
    (fun t x => (x.1,x.2.1+t*drift x.1,x.2.2))
    (fun t x => (x.1,x.2.1-t*drift x.1,x.2.2))
    (by intro t x; simp) (by intro t x; simp) (by fun_prop) (by fun_prop) (by intro x; simp)

def folding := (((spreadX.next spin).next bend).next squeezeY).next finish

theorem folding_end (x y z : ℝ) : folding.f 1 (x,y,z) = (out x y,height x y,z) := by
  simp [folding,Motion.next,spreadX,spin,turnMap,bend,squeezeY,finish,
    height,out,add_sub_assoc]

#print axioms folding_end
end Closing.Fold

