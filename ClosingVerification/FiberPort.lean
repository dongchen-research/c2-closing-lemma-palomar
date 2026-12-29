module

public import ClosingVerification.FiberRead
public import ClosingVerification.Transfer

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Recover the affine coordinates and both radius bounds directly
from the inequalities in homogeneous coordinates. -/
noncomputable section
namespace Closing.Local.Escape
open Angular Global Filtration Labels Set

theorem fiber_from (q : Bool) (p : Base) (v : Fiber) (hv : 0 < (coords v).1) :
    ∃ x, chart q x = intoM (p,v) := by
  let a := (coords v).1⁻¹
  let t := a * (coords v).2.1
  let x : Model := (((baseRead q p).1,(baseRead q p).2,if q then -t else t,
    a • (coords v).2.2.1),a • (coords v).2.2.2)
  have hb : basePos q x = p := base_read_all q p
  have hs : rawBlock q x = a • coords v := by
    have ha : a * (coords v).1 = 1 := inv_mul_cancel₀ hv.ne'
    refine Prod.ext ha.symm (Prod.ext ?_ rfl)
    cases q <;> simp [x,rawBlock,t]
  have hf : fiberPos q x = v := by
    change Global.unit 25 (pack (rawBlock q x)) = _
    rw [hs,pack_scale,coords,pack_unpack,unit_scale _ _ (inv_pos.mpr hv),unit_val]
  exact ⟨x,by rw [chart,hb,hf]⟩

theorem fiber_size (q : Bool) (x : Model) :
    max (up q (rawBlock q x)) (down q (rawBlock q x)) = ‖(x.1.2.2,x.2)‖ := by
  cases q <;> simp [up,down,rawBlock,Prod.norm_def,max_assoc,max_left_comm,max_comm]

variable {b : Box} {q : Bool} {R : ℝ} {x : Model} {p : Base} {v : Fiber}

theorem bounded_chart (h : localBound b q R (chart q x)) : Bounded b R q x := by
  refine ⟨cyl_spec.mp h.1,?_⟩
  have hn : 0 < ‖raw q x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (raw_ne q x))
  have hc : coords (chart q x).2 = ‖raw q x‖⁻¹ • rawBlock q x := by
    change unpack (fiberPos q x).val = _
    rw [fiber_val,unpack_scale]
    exact congrArg (fun y : Block => ‖raw q x‖⁻¹ • y) (unpack_pack (rawBlock q x))
  have hm := h.2.2
  rw [innerBand,hc,up_mul hn,down_mul hn,edge_mul hn,← mul_max_of_nonneg _ _ hn.le,
    fiber_size,mul_le_mul_iff_right₀ hn] at hm
  simpa only [edge,rawBlock,norm_one,mul_one] using hm

theorem local_recover (h : localBound b q R (intoM (p,v))) :
    ∃ x, Bounded b R q x ∧ chart q x = intoM (p,v) := by
  obtain ⟨x,hx⟩ := fiber_from q p v h.2.1
  exact ⟨x,bounded_chart (by rw [hx]; exact h),hx⟩

#print axioms local_recover
end Closing.Local.Escape

