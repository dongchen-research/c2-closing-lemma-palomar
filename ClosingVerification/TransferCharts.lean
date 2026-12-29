module

public import ClosingVerification.FiberRead
public import Mathlib.Topology.TietzeExtension

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Global continuous readings on the two compact parts of the affine charts.
A simultaneous extension of the full model coordinate suffices for all
single-point and two-point observations. -/
noncomputable section
open Set Topology
namespace Closing.Local.Escape
open Angular Global Filtration

theorem bounded_compact (b : Box) (R : ℝ) (q : Bool) :
    IsCompact {x | Bounded b R q x} := by
  let f (z : Base × (ℝ × Y) × Y) : Model :=
    (( (baseRead q z.1).1, (baseRead q z.1).2, z.2.1), z.2.2)
  have hc : Continuous f := by
    have h := (cont_read q).comp (continuous_fst (Y := (ℝ × Y) × Y))
    exact (h.fst.prodMk (h.snd.prodMk continuous_snd.fst)).prodMk continuous_snd.snd
  have he : {x | Bounded b R q x} =
      f '' (b.strip q ×ˢ Metric.closedBall 0 R) := by
    ext x
    constructor
    · intro h
      refine ⟨(basePos q x,x.1.2.2,x.2),⟨h.1,?_⟩,?_⟩
      · simpa [Metric.mem_closedBall] using h.2
      · simp [f,basePos,base_inverse]
    · rintro ⟨⟨p,u,v⟩,⟨hp,hu⟩,rfl⟩
      constructor
      · change base q (baseRead q p).1 (baseRead q p).2 ∈ _
        rwa [base_read_all]
      · simpa [Metric.mem_closedBall] using hu
  rw [he]
  exact ((b.stripComp q).prod (isCompact_closedBall _ _)).image hc

theorem chart_cont (q : Bool) : Continuous (chart q) := by
  have h := (chart_smooth q).continuous
  exact h.fst.subtype_mk (fun x => (chart q x).1.property) |>.prodMk
    (h.snd.subtype_mk (fun x => (chart q x).2.property))

theorem read_model (b : Box) (R : ℝ) :
    ∃ g : C(M,Model), ∀ q x, Bounded b R q x → g (chart q x) = x := by
  let A := {x // Bounded b R false x}
  let B := {x // Bounded b R true x}
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp (bounded_compact b R false)
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (bounded_compact b R true)
  let emb : A ⊕ B → M :=
    Sum.elim (fun x => chart false x.val) (fun x => chart true x.val)
  have hc : Continuous emb := continuous_sum_dom.mpr
    ⟨(chart_cont false).comp continuous_subtypeVal,(chart_cont true).comp continuous_subtypeVal⟩
  have hn (x : A) (y : B) : chart false x.val ≠ chart true y.val := by
    intro he
    have h' := congrArg intoCore he
    simp only [chart,intoCore_M,Prod.mk.injEq] at h'
    exact disjoint_left.mp b.disj x.property.1 (h'.1.symm ▸ y.property.1)
  have hi : Function.Injective emb := by
    rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (Subtype.ext (chart_injective false he))
    · exact (hn x y he).elim
    · exact (hn y x he.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (chart_injective true he))
  let f : C(A ⊕ B,Model) := ⟨Sum.elim Subtype.val Subtype.val,
    continuous_sum_dom.mpr ⟨continuous_subtypeVal,continuous_subtypeVal⟩⟩
  obtain ⟨g,hg⟩ := f.exists_extension' (hc.isClosedEmbedding hi)
  refine ⟨g,?_⟩
  rintro (_|_) x hx
  · exact congrFun hg (Sum.inl ⟨x,hx⟩)
  · exact congrFun hg (Sum.inr ⟨x,hx⟩)

theorem realizes_exists (b : Box) (R r : ℝ) (E : Sample.OutputEquiv) :
    ∃ c : Charts M, Realizes b R r E c := by
  obtain ⟨g,hg⟩ := read_model b R
  have hu : Continuous (fun p : M × M => uRead r (g p.1) (g p.2)) := by
    have hs := (smooth_inverse r).continuous.comp
      (show Continuous (fun p : M × M => ((g p.1).1.1,(g p.2).1.2.1,(g p.1).1.2.2))
        by fun_prop)
    exact (EuclideanSpace.equiv (Fin 13) ℝ).symm.continuous.comp hs.snd.snd
  let c : Charts M := {
    y := ⟨fun x => (g x).1.1,by fun_prop⟩
    z := ⟨fun x => zRead (g x).1.2.1,
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp g.continuous.fst.snd.fst⟩
    u := ⟨_,hu⟩
    l := ⟨fun x => ‖E (g x).2‖,by fun_prop⟩
    w := ⟨fun x => ‖E (g x).1.2.2.2‖,by fun_prop⟩
    t := ⟨fun x => (g x).1.2.2.1,by fun_prop⟩
    v := ⟨fun x => (g x).1.2.2.1,by fun_prop⟩ }
  refine ⟨c,?_⟩
  constructor
  case z =>
    intro q x hx
    change zRead (g (chart q x)).1.2.1 = _
    rw [hg q x hx]
  all_goals first
    | (intro x y hx hy; simp [c,hg false x hx,hg true y hy])
    | (intro q x hx; simp [c,hg q x hx])

#print axioms read_model
#print axioms realizes_exists
end Closing.Local.Escape

