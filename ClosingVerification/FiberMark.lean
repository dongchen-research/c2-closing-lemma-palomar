module

public import ClosingVerification.FiberFilter

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The marked set and the exact stage arrows, written in finite
coordinates. These are the forms used by a recurrent diagram. -/
noncomputable section
open scoped Manifold ContDiff
namespace Closing.Local.Escape
open Angular Global Filtration Set

namespace FilterData
variable {b : Box} {s : Formulas} {H : Base ≃ₘ[ℝ] Base}
    {C : Fin 4 → Collar} {R : ℝ} {E : Sample.OutputEquiv}
    {K : Set Concrete.V} {δ : ℝ} (d : FilterData b s H C R E K δ)

theorem arrow (i : Fin 4) (x : Model) (hx : Bounded b R (source i) x)
    (hp : basePos (source i) x ∈ (C i).K) :
    d.stage.arrow (chart (source i) x) (chart (target i) (s.step i x)) :=
  ⟨i,x,by rw [d.agreement]; exact ⟨hx,hp⟩,rfl,by rw [d.model]⟩

theorem mark (x : Model) (hd : basePos true x ∈ interior b.D)
    (he : basePos true x ∉ b.E) (hx : basePos true x ∈ b.strip true)
    (hy : basePos false (s.step 0 x) ∈ b.strip false)
    (hp : basePos true x ∈ (C 0).K) (hr : ‖(x.1.2.2,x.2)‖ < R) :
    chart true x ∈ d.regions.O := by
  have hn : 0 < ‖raw true x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (raw_ne true x))
  have hc : coords (chart true x).2 = ‖raw true x‖⁻¹ • rawBlock true x := by
    change unpack (fiberPos true x).val = _
    rw [fiber_val,unpack_scale]
    exact congrArg (fun y : Block => ‖raw true x‖⁻¹ • y) (unpack_pack (rawBlock true x))
  apply d.labels.mem_O (x := chart true x) d.stage C R (cyl_int hd) (fun h => he (cyl_spec.mp h)) (cyl_spec.mpr hx)
  · have hm : d.stage.map (chart true x) = chart false (s.step 0 x) :=
      d.step 0 x ⟨hx,hr.le⟩ hp
    rw [hm]
    exact cyl_spec.mpr hy
  · rw [hc]
    simpa only [Prod.smul_fst,rawBlock,smul_eq_mul,mul_one] using hn
  · rw [hc,up_mul hn,down_mul hn,edge_mul hn,← mul_max_of_nonneg _ _ hn.le,
      fiber_size,mul_lt_mul_iff_right₀ hn]
    simpa only [edge,rawBlock,norm_one,mul_one] using hr

#print axioms mark
end FilterData
end Closing.Local.Escape

