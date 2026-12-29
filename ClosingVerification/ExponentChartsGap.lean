module

public import ClosingVerification.ExponentChartsBridge
public import ClosingVerification.ExponentCellTangent

@[expose] public section
/-! Every tangent to a mark satisfies the estimates for a single gap
along the actual orbit. -/
noncomputable section
namespace Closing.Fold.Exponent
open Local Global Angular Nominal Tuning LinkRound
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false
variable [des : Closing.Design] [fig : Closing.OvalData]
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {p : Rect s}

theorem gap_control (u : Rows.Plan m) (hp : u.InBox p) (hb : SwitchBound d R)
    (n : ℕ) (j : Fin 4) (i : Fin 3)
    (x : Domain (RoundBox.box (s^4)) i.castSucc)
    (y : Domain (RoundBox.box (s^4)) i.succ)
    (hj : ((u.system hp).level.row n j).joined i x y)
    (v : Ends) : Control (s^4) u.t n v
      (fderiv ℝ (coord m.r (s^4) u.t (m.member p).stage.map (Unfold.gap n))
      ((u.system hp).tree.last n i.castSucc x) v) := by
  let X := u.state p.val n
  let g := u.cells X n j i
  let w : Arguments := (X.F x,X.R x,X.L y)
  obtain ⟨hw, hstart, hend⟩ := gap_data u n i hp j x y hj
  have hp' := (u.system hp).glue hb n j i x y hj
  rw [← hstart, ← hend] at hp'
  have H := (u.all_good hp n).2 j
  obtain ⟨hC,hEq⟩ := u.cells_data X (u.all_good hp n).1 j i
  have hg : DifferentiableAt ℝ g w := (hC.smooth w hw).differentiableAt (by decide)
  have he := graph_eq u X n i g hEq hw hg (p := p) hp'
  have hc := cross_conversion u p X n i g hg
  have sur := onto_initial (fderiv ℝ g w) (pow_pos m.scale.pos 4) n he hc
  obtain ⟨a,rfl⟩ := sur v
  have h₁ : 1/2 ≤ 1+p.val.2 := by
    have h₁ : -(100*s^10) ≤ p.val.2 := p.property.1.2
    linarith [H.row.round.small.bound]
  have h₂ : 1+p.val.2 ≤ 2 := by
    have h₂ : p.val.2 ≤ 100*s^10 := p.property.2.2
    linarith [H.row.round.small.bound]
  have hgrown := Cross.control u (hc a) hC hw H.row.round h₁ h₂
  rw [← hstart]
  rw [← he] at hgrown
  exact hgrown

#print axioms gap_control
end Closing.Fold.Exponent

