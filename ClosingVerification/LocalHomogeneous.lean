module
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import ClosingVerification.LocalCharts
public import ClosingVerification.LocalEstimates

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Normalized homogeneous transformations of the sphere fiber. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology Metric
namespace Closing.Local
open Global Angular
abbrev Block := ℝ × ℝ × Y × Y

def pack (x : Block) : E 26 :=
  WithLp.toLp 2 (cons (n := 25) x.1 (cons (n := 24) x.2.1
    (Fin.append x.2.2.1 x.2.2.2)))

def unpack (x : E 26) : Block :=
  (x 0,tail x.ofLp 0,fun i => tail (tail x.ofLp) (Fin.castAdd 12 i),
    fun i => tail (tail x.ofLp) (Fin.natAdd 12 i))

@[simp] theorem unpack_pack (x : Block) : unpack (pack x) = x := by
  simp only [pack,unpack,WithLp.ofLp_toLp,cons_head,tail_cons,Fin.append_left,Fin.append_right]

@[simp] theorem pack_unpack (x : E 26) : pack (unpack x) = x := by
  have h (z : Fin (12+12) → ℝ) :
      Fin.append (fun i => z (Fin.castAdd 12 i)) (fun i => z (Fin.natAdd 12 i)) = z := by
    funext i
    cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right]
  unfold pack unpack
  dsimp only
  rw [h,cons_tail,cons_tail]

theorem smooth_pack : ContDiff ℝ ∞ pack := by
  suffices hv : ContDiff ℝ ∞ (fun x => (pack x).ofLp) from
    (EuclideanSpace.equiv (Fin 26) ℝ).symm.contDiff.comp hv
  unfold pack
  dsimp only
  refine smooth_cons (by fun_prop) (smooth_cons (by fun_prop) ?_)
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;> fun_prop

theorem smooth_unpack : ContDiff ℝ ∞ unpack := by
  unfold unpack tail
  fun_prop

theorem unpack_scale (c : ℝ) (x : E 26) : unpack (c • x) = c • unpack x := rfl

theorem pack_scale (c : ℝ) (x : Block) : pack (c • x) = c • pack x := by
  apply Function.LeftInverse.injective (show Function.LeftInverse pack unpack from pack_unpack)
  simp [unpack_scale]

theorem unit_scale (x : E 26) (c : ℝ) (hc : 0 < c) :
    Global.unit 25 (c • x) = Global.unit 25 x := by
  by_cases hx : x = 0
  · simp [hx]
  apply Subtype.ext
  simp only [Global.unit,dite_eq_right (smul_ne_zero hc.ne' hx),dite_eq_right hx,
    norm_smul,Real.norm_eq_abs,abs_of_pos hc,mul_inv_rev,smul_smul,mul_assoc,
    inv_mul_cancel₀ hc.ne',mul_one]

theorem unit_smooth_ne {x : E 26} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (Global.unit 25 y).val) x := by
  have h : ContDiffAt ℝ ∞ (fun y : E 26 => ‖y‖⁻¹ • y) x := by
    have hi : ContDiffAt ℝ ∞ (fun y : E 26 => y) x := contDiffAt_id
    exact ((hi.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul hi
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hx] with y hy
  simp only [Global.unit,dite_eq_right (show y ≠ 0 from hy)]

structure Path where
  f : ℝ → Block → Block
  scale : ∀ (t c : ℝ) x, f t (c • x) = c • f t x
  smooth : ContDiff ℝ ∞ (fun p : ℝ × Block => f p.1 p.2)
  start : ∀ x, f 0 x = x

namespace Path
variable (p q : Path)
def F (t : ℝ) (x : E 26) := pack (p.f t (unpack x))
theorem F_scale (t c : ℝ) (x : E 26) : p.F t (c • x) = c • p.F t x := by
  simp [F,unpack_scale,p.scale,pack_scale]
theorem F_zero (t : ℝ) : p.F t 0 = 0 := by
  simpa using p.F_scale t 0 0
theorem F_smooth : ContDiff ℝ ∞ (fun z : ℝ × E 26 => p.F z.1 z.2) :=
  smooth_pack.comp (p.smooth.comp (contDiff_fst.prodMk (smooth_unpack.comp contDiff_snd)))

def lift (t : ℝ) (y : Fiber) : Fiber := Global.unit 25 (p.F t y.val)
theorem lift_unit (t : ℝ) {x : E 26} (hx : x ≠ 0) :
    p.lift t (Global.unit 25 x) = Global.unit 25 (p.F t x) := by
  have he : (Global.unit 25 x).val = ‖x‖⁻¹ • x := by
    simp only [Global.unit,dite_eq_right hx]
  unfold lift
  rw [he,F_scale,unit_scale _ _ (inv_pos.mpr (norm_pos_iff.mpr hx))]

variable (h : ∀ t x, q.f t (p.f t x) = x)
include h
theorem F_ne (t : ℝ) {x : E 26} (hx : x ≠ 0) : p.F t x ≠ 0 := by
  have hi : q.F t (p.F t x) = x := by simp [F,h]
  intro he
  rw [he,q.F_zero] at hi
  exact hx hi.symm

theorem lift_left (t : ℝ) (x : Fiber) : q.lift t (p.lift t x) = x := by
  change q.lift t (Global.unit 25 (p.F t x.val)) = x
  rw [q.lift_unit _ (p.F_ne q h t (ne_zero_of_mem_unit_sphere x))]
  simp [F,h,unit_val]

theorem lift_smooth (U : Set Base) : FamilySmooth U (fun _ => p.lift) := by
  intro x _ t _ y
  let j : Base × ℝ × E 26 → ℝ × E 26 := fun z => (z.2.1,(Global.unit 25 z.2.2).val)
  have hj : ContDiffAt ℝ ∞ j (x,t,y.val) :=
    (show ContDiffAt ℝ ∞ (fun z : Base × ℝ × E 26 => z.2.1) (x,t,y.val) by fun_prop).prodMk
      ((unit_smooth 25 y).comp (f := fun z : Base × ℝ × E 26 => z.2.2) (x,t,y.val) (show ContDiffAt ℝ ∞ (fun z : Base × ℝ × E 26 => z.2.2) (x,t,y.val) by fun_prop))
  have hn : p.F (j (x,t,y.val)).1 (j (x,t,y.val)).2 ≠ 0 :=
    p.F_ne q h t (ne_zero_of_mem_unit_sphere (Global.unit 25 y.val))
  exact (unit_smooth_ne hn).comp (f := fun z => p.F (j z).1 (j z).2) _
    (p.F_smooth.contDiffAt.comp (f := j) _ hj)

def onSphere (h : ∀ t x, q.f t (p.f t x) = x) (k : ∀ t x, p.f t (q.f t x) = x) (t : ℝ) : Fiber ≃ Fiber :=
  ⟨p.lift t,q.lift t,p.lift_left q h t,q.lift_left p k t⟩

end Path

structure Collar where
  U : Set Base
  K : Set Base
  opened : IsOpen U
  compact : IsCompact K
  inside : K ⊆ U

def homogeneous (p q : Path) (h : ∀ t x, q.f t (p.f t x) = x)
    (k : ∀ t x, p.f t (q.f t x) = x) (C : Collar) : Patch where
  U := C.U
  K := C.K
  opened := C.opened
  compact := C.compact
  inside := C.inside
  φ := fun _ t => p.onSphere q h k t
  start := by
    intro _ _
    apply Equiv.ext
    intro x
    change p.lift 0 x = x
    simp [Path.lift,Path.F,p.start,unit_val]
  fw := p.lift_smooth q h C.U
  bw := q.lift_smooth p k C.U

#print axioms homogeneous
end Closing.Local
