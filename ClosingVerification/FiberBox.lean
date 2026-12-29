module

public import ClosingVerification.LocalBase
public import ClosingVerification.FilterTraps

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Base hypotheses for lifting the inverse trapping to the sphere.
An arrow is indexed by its forward source and target. -/
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace Closing.Local.Escape
open Global

structure Box where
  D : Set Base
  E : Set Base
  strip : Bool → Set Base
  Dcomp : IsCompact D
  Ecomp : IsCompact E
  stripComp : ∀ q, IsCompact (strip q)
  cover : D \ E ⊆ strip false ∪ strip true
  disj : Disjoint (strip false) (strip true)

structure BaseConditions (b : Box) (H : Base ≃ₘ[ℝ] Base) (C : Fin 4 → Collar) : Prop where
  box : ∀ x ∈ b.D, H x ∈ interior b.D
  gaps : ∀ x ∈ b.E, H x ∈ interior b.E
  arms : ∀ q j y, y ∈ b.strip j → H y ∈ b.strip q →
    ∃ i, H y ∈ (C i).K ∧ source i = q ∧ target i = j

abbrev S3 := ↥(Sphere 3)
def cylinder (D : Set Base) : Set M := {x | x.1 ∈ fromPlane '' D}

theorem proj_cont {x : S3} (hx : x ≠ pole) : ContinuousAt proj x := by
  have ha := (proj_smooth x hx).continuousAt.comp (continuous_subtypeVal.continuousAt (x := x))
  simpa only [Function.comp_def,unit_val] using ha

theorem cyl_closed {D : Set Base} (hd : IsCompact D) : IsClosed (cylinder D) :=
  (hd.image fromPlane_cont).isClosed.preimage continuous_fst

theorem cyl_spec {D : Set Base} {x : Base} {y : Fiber} :
    intoM (x,y) ∈ cylinder D ↔ x ∈ D := by
  constructor
  · rintro ⟨z,hz,e⟩
    change fromPlane z = fromPlane x at e
    have he := congrArg proj e
    rw [proj_fromPlane,proj_fromPlane] at he
    exact he ▸ hz
  · exact fun h => ⟨_,h,rfl⟩

theorem cyl_int {D : Set Base} {x : Base} {y : Fiber} (h : x ∈ interior D) :
    intoM (x,y) ∈ interior (cylinder D) := by
  have hp : (intoM (x,y)).1 ≠ pole := fromPlane_ne _
  have hc : ContinuousAt (fun a : M => proj a.1) (intoM (x,y)) :=
    (proj_cont hp).comp continuousAt_fst
  have ht : proj (intoM (x,y)).1 ∈ interior D := by
    change proj (fromPlane x) ∈ _
    rwa [proj_fromPlane]
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hc (isOpen_interior.mem_nhds ht),
    (isOpen_ne_fun continuous_fst continuous_const).mem_nhds hp] with a ha he
  exact ⟨_,interior_subset ha,fromPlane_proj _ he⟩

theorem mem_cyl {D : Set Base} {p : M} (h : p ∈ cylinder D) :
    ∃ x ∈ D, p = intoM (x,p.2) := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,hx,Prod.ext he.symm rfl⟩

theorem pull_box (s : Stage) {D : Set Base} (hd : IsCompact D)
    (h : ∀ x ∈ D, s.data.H x ∈ interior D)
    (x : M) (hx : s.map x ∈ closure (cylinder D)) : x ∈ interior (cylinder D) := by
  rw [(cyl_closed hd).closure_eq] at hx
  obtain ⟨y,hy,he⟩ := mem_cyl hx
  let z := s.core.symm (y,(s.map x).2)
  have ht : x = intoM z := by
    apply s.map.homeo.injective
    change s.map x = s.map (intoM z)
    exact (he.trans (congrArg intoM (s.core.apply_symm_apply _).symm)).trans
      (s.compact_map.choose_spec.2.1 z).symm
  rw [ht]
  exact cyl_int (h y hy)

end Closing.Local.Escape

