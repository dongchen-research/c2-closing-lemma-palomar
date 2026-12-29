module

public import ClosingVerification.FiberPort
public import ClosingVerification.TransferCharts

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Both affine charts identify the model with the open positive
hemisphere over the complement of the compactification point. -/
noncomputable section
namespace Closing.Local.Escape
open Angular Global Filtration Set Filter Topology

def north : Set M := {v | v.1 ≠ pole ∧ 0 < (coords v.2).1}

theorem open_north : IsOpen north :=
  by
    have h₁ : IsOpen {v : M | v.1 ≠ pole} := isOpen_ne_fun continuous_fst continuous_const
    have h₂ : IsOpen {v : M | 0 < (coords v.2).1} :=
      isOpen_lt continuous_const (coord_cont.comp (continuous_snd (X := S3))).fst
    exact h₁.inter h₂

def recover (q : Bool) (v : M) : Model :=
  let u := baseRead q (proj v.1)
  let x := coords v.2
  let a := x.1⁻¹
  let t := a * x.2.1
  ((u.1,u.2,if q then -t else t,a • x.2.2.1),a • x.2.2.2)

theorem recover_cont (q : Bool) {v : M} (h : v ∈ north) : ContinuousAt (recover q) v := by
  have hu : ContinuousAt (fun z : M => baseRead q (proj z.1)) v :=
    (cont_read q).continuousAt.comp ((proj_cont h.1).comp continuousAt_fst)
  have hx : ContinuousAt (fun z : M => coords z.2) v :=
    (coord_cont.comp continuous_snd).continuousAt
  have ha := hx.fst.inv₀ h.2.ne'
  have ht := ha.mul hx.snd.fst
  refine (hu.fst.prodMk (hu.snd.prodMk (ContinuousAt.prodMk ?_ (ha.smul hx.snd.snd.fst)))).prodMk
    (ha.smul hx.snd.snd.snd)
  cases q
  · exact ht
  · exact ht.neg

theorem chart_north (q : Bool) (x : Model) : chart q x ∈ north := by
  refine ⟨fromPlane_ne _,?_⟩
  change 0 < (unpack (fiberPos q x).val).1
  rw [fiber_val,unpack_scale]
  change 0 < ‖raw q x‖⁻¹ * raw q x 0
  rw [raw_first,mul_one]
  exact inv_pos.mpr (norm_pos_iff.mpr (raw_ne _ _))

theorem chart_recover (q : Bool) {v : M} (h : v ∈ north) : chart q (recover q v) = v := by
  let a := (coords v.2).1⁻¹
  have hs : rawBlock q (recover q v) = a • coords v.2 := by
    have ha : a * (coords v.2).1 = 1 := inv_mul_cancel₀ h.2.ne'
    refine Prod.ext ha.symm (Prod.ext ?_ rfl)
    cases q <;> simp [recover,rawBlock,a]
  have hf : fiberPos q (recover q v) = v.2 := by
    change Global.unit 25 (pack (rawBlock q (recover q v))) = _
    rw [hs,pack_scale,coords,pack_unpack,unit_scale _ _ (inv_pos.mpr h.2),unit_val]
  have hb : basePos q (recover q v) = proj v.1 := base_read_all q _
  exact Prod.ext ((congrArg fromPlane hb).trans (fromPlane_proj v.1 h.1)) hf

theorem recover_chart (q : Bool) (x : Model) : recover q (chart q x) = x :=
  chart_injective q (chart_recover q (chart_north q x))

theorem chart_open (q : Bool) : IsOpenMap (chart q) := by
  intro U hu
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  have hv := chart_north q x
  have ht : recover q (chart q x) ∈ U := by rw [recover_chart]; exact hx
  filter_upwards [open_north.mem_nhds hv,(recover_cont q hv) (hu.mem_nhds ht)] with v hv hi
  exact ⟨recover q v,hi,chart_recover q hv⟩

#print axioms chart_open
end Closing.Local.Escape

