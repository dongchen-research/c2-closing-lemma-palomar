module

public import ClosingVerification.LocalHomogeneous
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Homogeneous isotopy through diagonal matrices, a rotation of the
scalar and first unstable coordinate, and a translation shear. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology Metric
namespace Closing.Local
open Global Angular Real
namespace Path

def thenPath (p q : Path) : Path where
  f t x := q.f t (p.f t x)
  scale := by intro t c x; rw [p.scale,q.scale]
  start := by intro x; rw [p.start,q.start]
  smooth := q.smooth.comp (contDiff_fst.prodMk p.smooth)

def shift (b : ℝ) : Path where
  f t x := (x.1,x.2.1+t*b*x.1,x.2.2)
  scale := by
    intro t c x
    simp only [Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    congr 2
    ring
  start := by intro x; simp
  smooth := by fun_prop

def diag (a l : ℝ) : Path where
  f t x := (x.1,exp (t*a)*x.2.1, exp (t*(-l)) • x.2.2.1, exp (t*l) • x.2.2.2)
  scale := by
    intro t c x
    simp only [Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      smul_comm c,mul_left_comm c]
  start := by intro x; simp
  smooth := by fun_prop

def spin (θ : ℝ) : Path where
  f t x := (x.1, cos (t*θ)*x.2.1 - sin (t*θ)*x.2.2.2 0, x.2.2.1,
    cons (sin (t*θ)*x.2.1 + cos (t*θ)*x.2.2.2 0) (tail x.2.2.2))
  scale := by
    intro t c x
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
    · change cos (t*θ)*(c*x.2.1) - sin (t*θ)*(c*x.2.2.2 0) =
        c*(cos (t*θ)*x.2.1 - sin (t*θ)*x.2.2.2 0)
      ring
    · funext i
      cases i using Fin.cases with
      | zero =>
        change sin (t*θ)*(c*x.2.1) + cos (t*θ)*(c*x.2.2.2 0) =
          c*(sin (t*θ)*x.2.1 + cos (t*θ)*x.2.2.2 0)
        ring
      | succ i =>
        simp only [Prod.smul_snd,Pi.smul_apply,cons_succ]
        rfl
  start := by intro x; simp
  smooth := by
    refine ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (by fun_prop)
      (ContDiff.prodMk (by fun_prop) ?_))
    exact smooth_cons (by fun_prop) (smooth_tail (by fun_prop))

theorem spin_left (θ t : ℝ) (x : Block) : (spin (-θ)).f t ((spin θ).f t x) = x := by
  simp only [spin,mul_neg,cos_neg,sin_neg,cons_head,tail_cons]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
  · dsimp only
    linear_combination x.2.1 * (sin_sq_add_cos_sq (t*θ))
  · dsimp only
    convert cons_tail x.2.2.2 using 2
    linear_combination x.2.2.2 0 * (sin_sq_add_cos_sq (t*θ))

theorem shift_left (b t : ℝ) (x : Block) : (shift (-b)).f t ((shift b).f t x) = x := by
  simp [shift]

theorem diag_left (a l t : ℝ) (x : Block) :
    (diag (-a) (-l)).f t ((diag a l).f t x) = x := by
  simp [diag,exp_neg,inv_smul_smul₀ (exp_ne_zero _),smul_inv_smul₀ (exp_ne_zero _)]

theorem spin_pi (x : Block) :
    (spin π).f 1 x = (x.1,-x.2.1,x.2.2.1,flip x.2.2.2) := by
  simp [spin,flip]

theorem spin_zero (x : Block) : (spin 0).f 1 x = x := by simp [spin]

def positive (θ a l b : ℝ) : Path := ((spin θ).thenPath (diag a l)).thenPath (shift b)
def negative (θ a l b : ℝ) : Path :=
  ((shift (-b)).thenPath (diag (-a) (-l))).thenPath (spin (-θ))

theorem left (θ a l b t : ℝ) (x : Block) :
    (negative θ a l b).f t ((positive θ a l b).f t x) = x := by
  simp only [positive,negative,thenPath,shift_left,diag_left,spin_left]

theorem right (θ a l b t : ℝ) (x : Block) :
    (positive θ a l b).f t ((negative θ a l b).f t x) = x := by
  have h := spin_left (-θ) t
  have k := diag_left (-a) (-l) t
  have j := shift_left (-b) t
  simp only [neg_neg] at h k j
  simp only [positive,negative,thenPath,h,k,j]

end Path
def elementary (θ a l b : ℝ) : Collar → Patch :=
  homogeneous (Path.positive θ a l b) (Path.negative θ a l b)
    (Path.left θ a l b) (Path.right θ a l b)

#print axioms elementary
end Closing.Local
