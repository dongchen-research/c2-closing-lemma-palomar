module

public import ClosingVerification.FiberAtlas

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Smooth extension of both inverse charts near every embedded
point in the positive hemisphere over the affine base. -/
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Closing.Local.Escape
open Global

theorem read_smooth (q : Bool) : ContDiff ℝ ∞ (baseRead q) := by
  cases q
  · exact Cutoff.smooth_read
  · change ContDiff ℝ ∞ (fun p : Base => (p 0 - 14,(2:ℝ) • tail p.ofLp))
    unfold tail
    fun_prop

theorem recover_smooth (q : Bool) {v : M} (h : v ∈ north) :
    ContDiffAt ℝ ∞ (recover q ∘ retract) (embed v) := by
  have hp : ContDiffAt ℝ ∞ (fun z : Global.A => proj (retract z).1) (embed v) :=
    (proj_smooth v.1 h.1).comp (f := Prod.fst) (embed v) contDiffAt_fst
  have hu : ContDiffAt ℝ ∞ (fun z : Global.A => baseRead q (proj (retract z).1)) (embed v) :=
    (read_smooth q).contDiffAt.comp _ hp
  have hx : ContDiffAt ℝ ∞ (fun z : Global.A => coords (retract z).2) (embed v) :=
    smooth_unpack.contDiffAt.comp (f := fun z => (retract z).2.val) _ (retract_smooth v).snd
  have ha := hx.fst.inv (by simpa only [retract_embed] using h.2.ne')
  have ht := ha.mul hx.snd.fst
  refine (hu.fst.prodMk (hu.snd.prodMk (ContDiffAt.prodMk ?_ (ha.smul hx.snd.snd.fst)))).prodMk
    (ha.smul hx.snd.snd.snd)
  cases q
  · exact ht
  · exact ht.neg

#print axioms recover_smooth
end Closing.Local.Escape

