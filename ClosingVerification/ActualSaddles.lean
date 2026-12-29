module

public import ClosingVerification.ArrowCut
public import ClosingVerification.SaddleModel
public import ClosingVerification.MovingFrame

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Actual periodic itineraries use the fixed chart pair and the two
extended saddle maps. All period and time quantifiers are inside a
single neighborhood of the original map. -/
noncomputable section
open scoped Manifold ContDiff
open Filter Set Topology
namespace Closing.Local.Split
open Angular Escape Escape.FilterData Global Filtration Saddle Saddle.GraphGrowth
set_option maxHeartbeats 2000000

def qInverse (r : Rates) := (atQ.trans (diagQ r)).trans atQ.symm

theorem qInverse_eq (r : Rates) (x : Model) : qInverse r x = r.invQ x := by
  change atQ.symm (diagQ r (atQ x)) = _
  rw [← stepQ,atQ.symm_apply_apply]

variable {s : Formulas} {H : Base ≃ₘ[ℝ] Base}
    {C : Fin 4 → Collar} {R : ℝ} {E : Sample.OutputEquiv}
    {K : Set Concrete.V} {δ : ℝ} (d : FilterData Fold.box s H C R E K δ)

def OnWindows (s : Formulas) (L U : Set Model) (F G : Global.Diff → Model → Model) : Prop :=
  ∃ W V : Set Model, IsOpen W ∧ IsOpen V ∧ L ⊆ W ∧ s.step 3 '' U ⊆ V ∧
  ∀ g, EqOn (F g) (localMap false false g) W ∧
    EqOn (G g) (localMap true true (reverseDiff g)) V

theorem window_extensions (a : Fold.Built s.rates H C) {L U : Set Model}
    (hL : IsCompact L) (hU : IsCompact U) (iL : L ⊆ inner s R 1) (iU : U ⊆ inner s R 3) :
    ∃ U₀ V₀ : Global.Diff → Model → Model,
      Vanishes d.stage.map U₀ ∧ Vanishes d.stage.map V₀ ∧
      OnWindows s L U (fun g z => s.rates.P z + U₀ g z)
        (fun g z => s.rates.invQ z + V₀ g z) := by
  obtain ⟨W,hW,h₁,h₂,h₃⟩ := exists_open_between_and_isCompact_closure hL (inner_open _ _ _) iL
  obtain ⟨V,hV,k₁,k₂,k₃⟩ := exists_open_between_and_isCompact_closure hU (inner_open _ _ _) iU
  obtain ⟨u,hu,hf⟩ := d.forward_cut a 1 h₃ h₂
  obtain ⟨v,hv,hg⟩ := d.backward_cut a 3 k₃ k₂
  have ht : Vanishes (reverseDiff d.stage.map) v := hv
  have hv' := (ht.along (q := d.stage.map) (j := reverseDiff) reverse_cont.continuousAt rfl).pre
    (qInverse s.rates).toContinuousLinearMap
  refine ⟨u,_,hu,hv',W,(s.step 3) '' V,hW,(s.step 3).toHomeomorph.isOpenMap V hV,
    h₁,image_mono k₁,?_⟩
  intro g
  refine ⟨fun x hx => hf g x (subset_closure hx),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  change s.rates.invQ (s.step 3 x) + v (reverseDiff g) (qInverse s.rates (s.step 3 x)) =
    localMap true true (reverseDiff g) (s.step 3 x)
  have hh : s.rates.invQ (s.step 3 x) = x := (s.step 3).symm_apply_apply x
  rw [qInverse_eq,hh]
  exact hg _ x (subset_closure hx)

theorem actual_saddles (a : Fold.Built s.rates H C) {L U : Set Model}
    (hL : IsCompact L) (hU : IsCompact U) (iL : L ⊆ inner s R 1) (iU : U ⊆ inner s R 3) (hb : Separated s.rates) :
    ∃ (F G : Global.Diff → Model → Model) (e : Global.Diff → VP ≃ VP)
      (m : Global.Diff → VQ ≃ VQ) (c : Mixed.Frame d.stage.map),
      OnWindows s L U F G ∧
      RegularAt d.stage.map F ∧ RegularAt d.stage.map G ∧
      F d.stage.map = s.rates.P ∧ G d.stage.map = s.rates.invQ ∧
      Prepared d.stage.map (fun q x => atP (F q (atP.symm x))) e ∧
      Prepared d.stage.map (fun q x => atQ (G q (atQ.symm x))) m ∧
      RegularAt d.stage.map (fun q => ⇑(c.P q)) ∧ RegularAt d.stage.map (fun q => ⇑(c.Q q).symm) ∧
      (∀ q x, atP (c.P q x) = e q (atP x)) ∧ (∀ q x, atQ (c.Q q x) = m q (atQ x)) := by
  obtain ⟨U,V,hU,hV,ho⟩ := window_extensions d a hL hU iL iU
  obtain ⟨e,he⟩ := prepareP hb hU
  obtain ⟨m,hm⟩ := prepareQ hb hV
  have hcoord {X W T Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup T] [NormedSpace ℝ T]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : Global.Diff → Space X W T Z → Space X W T Z}
      {b : Global.Diff → Space X W T Z ≃ Space X W T Z} (h : Prepared d.stage.map D b) :
      Coordinates d.stage.map b := by
    obtain ⟨_,_,_,_,ha,_⟩ := h
    exact ha
  have hp := (hcoord he).regroup atP
  have hq := (hcoord hm).regroup atQ
  let c : Mixed.Frame d.stage.map :=
    ⟨fun q => Coordinates.pull atP (e q),fun q => Coordinates.pull atQ (m q),hp.base,hq.base,hp.bwd,hq.fwd⟩
  have hf : ContDiff ℝ 2 s.rates.P :=
    (contMDiff_iff_contDiff.mp s.rates.pMap.contMDiff).of_le (by simp)
  have hg : ContDiff ℝ 2 s.rates.invQ :=
    (contMDiff_iff_contDiff.mp s.rates.qMap.symm.contMDiff).of_le (by simp)
  refine ⟨_,_,e,m,c,ho,(RegularAt.const hf).add hU.1,(RegularAt.const hg).add hV.1,
    ?_,?_,he,hm,hp.fwd,hq.bwd,?_,?_⟩
  · funext x; simp [hU.2.1]
  · funext x; simp [hV.2.1]
  · intro q x; exact atP.apply_symm_apply _
  · intro q x; exact atQ.apply_symm_apply _

#print axioms window_extensions
#print axioms actual_saddles
end Closing.Local.Split
