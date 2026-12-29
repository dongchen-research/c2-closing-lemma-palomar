module

public import ClosingVerification.LocalSwitch

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Fiber composition at a common base point and parameter. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology
namespace Closing.Local
open Global Angular

theorem FamilySmooth.after {U : Set Base} {u v : Base → ℝ → Fiber → Fiber}
    (hu : FamilySmooth U u) (hv : FamilySmooth U v) :
    FamilySmooth U (fun x t y => v x t (u x t y)) := by
  intro x hx t ht y
  let j : Base × ℝ × E 26 → Base × ℝ × E 26 := fun z => (z.1,z.2.1,radialFamily u z)
  have hj : ContDiffAt ℝ ∞ j (x,t,y.val) := by
    refine ContDiffAt.prodMk (by fun_prop) (ContDiffAt.prodMk (by fun_prop) (hu x hx t ht y))
  have h : ContDiffAt ℝ ∞ (radialFamily v) (j (x,t,y.val)) := by
    simpa only [j,radialFamily,unit_val] using hv x hx t ht (u x t y)
  have he : radialFamily v ∘ j = radialFamily (fun x t y => v x t (u x t y)) := by
    funext z
    simp only [Function.comp_apply,j,radialFamily,unit_val]
  rw [← he]
  exact h.comp _ hj

def Patch.collar (q : Patch) : Collar := ⟨q.U,q.K,q.opened,q.compact,q.inside⟩

def complete (q : Patch) : Patch where
  U := q.U
  K := q.K
  opened := q.opened
  compact := q.compact
  inside := q.inside
  φ x t := (q.φ x t).trans ((swapPatch q.collar).φ x t)
  start := by
    intro x hx
    rw [q.start x hx,(swapPatch q.collar).start x hx]
    rfl
  fw := q.fw.after (swapPatch q.collar).fw
  bw := (swapPatch q.collar).bw.after q.bw

theorem complete_eq (G : Physical → Y) (q : Patch) (z : Base) (x : Model)
    (h : q.φ z 1 (fiberPos false x) = fiberPos false (shifted G x)) :
    (complete q).φ z 1 (fiberPos false x) = fiberPos true (switch G x) := by
  change (swapPatch q.collar).φ z 1 (q.φ z 1 (fiberPos false x)) = _
  rw [h,swapPatch_eq]

#print axioms complete_eq
end Closing.Local
