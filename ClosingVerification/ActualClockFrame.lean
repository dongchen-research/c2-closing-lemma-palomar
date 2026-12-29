module

public import ClosingVerification.ClockSaddle
public import ClosingVerification.ActualSaddles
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

def pStep (F : Global.Diff → Model → Model) (g : Global.Diff) (x : VP) :=
  atP (F g (atP.symm x))
def qStep (G : Global.Diff → Model → Model) (g : Global.Diff) (x : VQ) :=
  atQ (G g (atQ.symm x))

variable {s : Formulas} {H : Base ≃ₘ[ℝ] Base}
    {C : Fin 4 → Collar} {R : ℝ} {E : Sample.OutputEquiv}
    {K : Set Concrete.V} {δ : ℝ} (d : FilterData Fold.box s H C R E K δ)

theorem actual_clocks (a : Fold.Built s.rates H C) {L U : Set Model}
    (hL : IsCompact L) (hU : IsCompact U) (iL : L ⊆ inner s R 1) (iU : U ⊆ inner s R 3) (hb : Separated s.rates) :
    ∃ (F G : Global.Diff → Model → Model) (e : Global.Diff → VP ≃ VP)
      (m : Global.Diff → VQ ≃ VQ) (c : Mixed.Frame d.stage.map) (β γ θ A B : Global.Diff → ℝ), ∃ D J D' J',
      OnWindows s L U F G ∧
      pStep F d.stage.map = diagP s.rates ∧ qStep G d.stage.map = diagQ s.rates ∧
      ClockForm d.stage.map s.rates (pStep F) e (fun _ => LinearIsometryEquiv.refl ℝ ℝ) β A D J ∧
      ClockForm d.stage.map s.rates (qStep G) m (fun q => rotation (θ q)) γ B D' J' ∧
      θ d.stage.map = phase ∧ ContinuousAt θ d.stage.map ∧
      RegularAt d.stage.map (fun q => ⇑(c.P q)) ∧ RegularAt d.stage.map (fun q => ⇑(c.Q q).symm) ∧
      (∀ q x, atP (c.P q x) = e q (atP x)) ∧ (∀ q x, atQ (c.Q q x) = m q (atQ x)) := by
  obtain ⟨F,G,e,n,_,ho,hF,hG,nF,nG,he,hn,_⟩ := actual_saddles d a hL hU iL iU hb
  have fp : RegularAt d.stage.map (pStep F) := (hF.pre atP.symm.contDiff).post atP.contDiff
  have fq : RegularAt d.stage.map (qStep G) := (hG.pre atQ.symm.contDiff).post atQ.contDiff
  have ep : pStep F d.stage.map = diagP s.rates := by
    funext x
    rw [pStep,nF,stepP,atP.apply_symm_apply]
  have eq : qStep G d.stage.map = diagQ s.rates := by
    funext x
    rw [qStep,nG,stepQ,atQ.apply_symm_apply]
  obtain ⟨β,A,D,J,hp₀⟩ := clockP fp ep he
  obtain ⟨m,θ,γ,B,D',J',hθ,hθ',hq₀⟩ := clockQ fq eq hn
  have hp := hp₀.coord.regroup atP
  have hq := hq₀.coord.regroup atQ
  let c : Mixed.Frame d.stage.map :=
    ⟨fun q => Coordinates.pull atP (e q),fun q => Coordinates.pull atQ (m q),hp.base,hq.base,hp.bwd,hq.fwd⟩
  refine ⟨F,G,e,m,c,β,γ,θ,A,B,D,J,D',J',ho,ep,eq,hp₀,hq₀,hθ,hθ',hp.fwd,hq.bwd,?_,?_⟩
  · intro q x; exact atP.apply_symm_apply _
  · intro q x; exact atQ.apply_symm_apply _

#print axioms actual_clocks
end Closing.Local.Split
