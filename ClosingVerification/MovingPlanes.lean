module

public import ClosingVerification.ActualSaddles
public import ClosingVerification.MovingTails

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The strong coordinate is estimated on the extended, centered model,
then transferred to a neighborhood of each prescribed window. -/
noncomputable section
namespace Closing.Local.Split
open scoped Manifold ContDiff
open Filter Topology Metric Set Angular Escape Escape.FilterData Global Filtration Saddle Saddle.GraphGrowth
open Mixed.Frame
set_option maxHeartbeats 1300000

variable {s : Formulas} {H : Base ≃ₘ[ℝ] Base}
    {C : Fin 4 → Collar} {R : ℝ} {E : Sample.OutputEquiv}
    {K : Set Concrete.V} {δ : ℝ} (d : FilterData Fold.box s H C R E K δ)

theorem moving_planes (a : Fold.Built s.rates H C) {L U : Set Model}
    (hL : IsCompact L) (hU : IsCompact U) (iL : L ⊆ inner s R 1) (iU : U ⊆ inner s R 3)
    (hb : Separated s.rates) :
    ∃ c : Mixed.Frame d.stage.map,
      RegularAt d.stage.map (fun q => ⇑(c.P q)) ∧
      RegularAt d.stage.map (fun q => ⇑(c.Q q).symm) ∧
      ∀ᶠ g in 𝓝 d.stage.map,
        (∀ x ∈ L, x.2 = 0 → c.strongP g x = 0) ∧
        (∀ x ∈ s.step 3 '' U, x.1.2.2.2 = 0 → c.strongQ g x = 0) := by
  obtain ⟨F,G,e,m,c,ho,_,_,_,_,he,hm,hp,hq,ep,eq⟩ := actual_saddles d a hL hU iL iU hb
  obtain ⟨_,_,_,_,_,_,_,_,_,h₁⟩ := he
  obtain ⟨_,_,_,_,_,_,_,_,_,h₂⟩ := hm
  obtain ⟨W,V,hW,hV,iW,iV,heq⟩ := ho
  have h₃ : ∀ᶠ g in 𝓝 d.stage.map, ∀ x ∈ L, (c.P g).symm x ∈ W := by
    apply hL.eventually_forall_of_forall_eventually
    intro x hx
    exact (c.P_reg x).value (hW.mem_nhds (by change (c.P d.stage.map).symm x ∈ W; rw [c.P_id]; exact iW hx))
  have h₄ : ∀ᶠ g in 𝓝 d.stage.map, ∀ x ∈ s.step 3 '' U, (c.Q g).symm x ∈ V := by
    apply (hU.image (s.step 3).continuous).eventually_forall_of_forall_eventually
    intro x hx
    exact (hq x).value (hV.mem_nhds (by change (c.Q d.stage.map).symm x ∈ V; rw [c.Q_id]; exact iV hx))
  refine ⟨c,hp,hq,?_⟩
  filter_upwards [h₁,h₂,h₃,h₄] with g hg hk hw hv
  constructor
  · intro x hx hx₀
    let y := (c.P g).symm x
    have hy : e g (atP y) = atP x := by rw [← ep]; simp [y]
    have hu := (hg.1 (e g (atP y))).2.2.1.mpr (by rw [hy]; exact hx₀)
    dsimp only at hu
    rw [(e g).symm_apply_apply,atP.symm_apply_apply,← ep] at hu
    change (c.P g (F g y)).2 = 0 at hu
    rw [show F g y = _ from (heq g).1 (hw x hx)] at hu
    exact hu
  · intro x hx hx₀
    let y := (c.Q g).symm x
    have hy : m g (atQ y) = atQ x := by rw [← eq]; simp [y]
    have hu := (hk.1 (m g (atQ y))).2.2.1.mpr (by rw [hy]; exact hx₀)
    dsimp only at hu
    rw [(m g).symm_apply_apply,atQ.symm_apply_apply,← eq] at hu
    change (c.Q g (G g y)).1.2.2.2 = 0 at hu
    rw [show G g y = _ from (heq g).2 (hv x hx)] at hu
    exact hu

#print axioms moving_planes
end Closing.Local.Split
