module

public import ClosingVerification.FiberPolar
public import ClosingVerification.FiberLinear

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Passage from a uniform homogeneous switch estimate to strict cone
invariance on the unit sphere for the composite of the shear and turn. -/
noncomputable section
open Real Set
namespace Closing.Local.Escape
open Angular Global

def switched (S : Shear) (p : Base) (x : Block) : Block :=
  (x.1,-x.2.2.1 0,S.g (p,1) x - x.2.2.2,cons x.2.1 (tail x.2.2.1))

variable {R : ℝ} {S : Shear} {p : Base}
theorem Lower.block (h : Lower R S p) (hr : 0 < R) (x : Block) (hx : x ≠ 0)
    (hy : switched S p x ≠ 0) : Carries R false true x (switched S p x) := by
  have he : edge R (switched S p x) = edge R x := rfl
  have hn : down true (switched S p x) = up false x := switch_norm x.2.1 x.2.2.1
  have ht : ‖S.g (p,1) x‖ ≤ up true (switched S p x) + down false x :=
    norm_le_norm_sub_add _ _
  have hh (hv : edge R x ≤ up false x) (hl : down false x ≤ 2*up false x) :
      4*up false x ≤ ‖S.g (p,1) x‖ := h x.1 (x.2.1,x.2.2.1) x.2.2.2 hv hl
  refine ⟨?_,?_,fun hp => hp⟩
  · intro hf
    have hp := hf.pos hr hx
    have hm := hh hf.2 (by linarith only [hf.1,hp])
    exact ⟨by linarith [hf.1],by linarith [hf.1,hf.2]⟩
  · intro hb
    have hp := hb.pos hr hy
    have h₁ := hb.1
    have h₂ := hb.2
    rw [he,hn] at h₂
    have hm : 2*up false x < down false x := by
      by_contra! hl
      linarith [hh h₂ hl]
    exact ⟨by linarith,by linarith⟩

theorem Lower.patch (h : Lower R S p) (hr : 0 < R) (C : Collar) :
    Preserves R false true ((complete (S.patch C)).φ p 1) := by
  intro v
  let z := S.F (p,1) v.val
  have hz : z ≠ 0 := fun e =>
    ne_zero_of_mem_unit_sphere v ((S.F _).injective (e.trans (S.zero _).symm))
  have he : (Path.turn (π/2)).F 1 z = pack (switched S p (coords v)) := by
    rw [Path.F,show z = _ from S.F_apply _ _,unpack_pack,Path.turn_pi]
    simp only [coords,switched,shear,neg_sub]
  have hn := Path.F_ne _ _ (Path.turn_left (π/2)) 1 hz
  rw [he] at hn
  have hy : switched S p (coords v) ≠ 0 := by
    intro e
    rw [e] at hn
    exact hn (by simpa using pack_scale 0 0)
  change Carries R false true (coords v) (coords ((Path.turn (π/2)).lift 1 (Global.unit 25 z)))
  rw [Path.lift_unit _ _ hz,he]
  exact (h.block hr _ (coord_ne v) hy).normalize hy

#print axioms Lower.patch
end Closing.Local.Escape

