module

public import ClosingVerification.ClockWindows
public import ClosingVerification.ClockControl

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A retained visit in a periodic list is a pair of actual controlled
trajectories in the same frames used to solve the switch. -/
noncomputable section
namespace Closing.StripPeriodic
open Angular Local Local.Split Local.Escape Mixed Mixed.Frame Global Filtration Carry
open Filter Topology Set Saddle Saddle.GraphGrowth
set_option maxHeartbeats 1650000
variable {f g : Global.Diff} {C : Frame f} {L U : Set Model}
    {P : VP → VP} {Q : VQ → VQ} {O : Concrete.Z ≃ₗᵢ[ℝ] Concrete.Z}
    {v : Visit} {x : M} {H R β γ A B D ε : ℝ}

def size (H : ℝ) : ℝ :=
  (1 + ‖atP.toContinuousLinearMap‖ + ‖atQ.toContinuousLinearMap‖) * H

theorem size_pos (hH : 0 < H) : 0 < size H := by unfold size; positivity

theorem sizeP {x : Model} (h : ‖x‖ ≤ H) : ‖atP x‖ ≤ size H :=
  (atP.toContinuousLinearMap.le_opNorm x).trans (mul_le_mul
    (by linarith [norm_nonneg atQ.toContinuousLinearMap] :
     ‖atP.toContinuousLinearMap‖ ≤ 1 + ‖atP.toContinuousLinearMap‖ + ‖atQ.toContinuousLinearMap‖)
    h (norm_nonneg _) (by positivity))

theorem sizeQ {x : Model} (h : ‖x‖ ≤ H) : ‖atQ x‖ ≤ size H :=
  (atQ.toContinuousLinearMap.le_opNorm x).trans (mul_le_mul
    (by linarith [norm_nonneg atP.toContinuousLinearMap] :
     ‖atQ.toContinuousLinearMap‖ ≤ 1 + ‖atP.toContinuousLinearMap‖ + ‖atQ.toContinuousLinearMap‖)
    h (norm_nonneg _) (by positivity))

def Controls {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : Space V Y ℝ W → Space V Y ℝ W) (O : V ≃ₗᵢ[ℝ] V) (H β A D ε : ℝ) : Prop :=
  ∀ n : ℕ, ∀ y : ℕ → Space V Y ℝ W, (∀ i ≤ n, ‖y i‖ ≤ size H) →
    (∀ i < n, y (i+1) = F (y i)) → GoodPath y n O β A D ε

theorem full_steps (hv : VisitBounds C g H (ε/2) x v)
    (ha : Local.Split.Agrees C g L U P Q)
    (hp : stay (C.P g) g false L v.1 (pPath C g x))
    (hq : stay (C.Q g) (reverseDiff g) true U v.2 (qPath C g x v))
    (cp : Controls P (LinearIsometryEquiv.refl ℝ ℝ) H β A D ε)
    (cq : Controls Q O H γ B D ε)
    (h₁ : (β/A)*(D+ε) ≤ 1/128) (h₂ : (β/B)*(D+ε) ≤ 1/128) :
    PassageSteps (pPath C g x) (qPath C g x v) β γ A B D ε v.1 v.2 := by
  let u := fun i => atP (pPath C g x i)
  let w := fun i => atQ (qPath C g x v i)
  have hP := cp v.1 u (fun i hi => sizeP (hv.p i hi)) (by
    intro i hi
    unfold u
    rw [(hp i hi).2,ha.p _ (hp i hi).1])
  have hQ := cq v.2 w (fun i hi => sizeQ (hv.q i hi)) (by
    intro i hi
    unfold w
    rw [(hq i hi).2,ha.q _ (hq i hi).1])
  obtain ⟨η,hη,hc,ht⟩ := hP.clock
  obtain ⟨ξ,hξ,hc',ht'⟩ := hQ.clock
  refine ⟨hv.clock_steps O (fun i => ‖u i‖) (fun i => ‖w i‖) hη hξ hc hc' ht ht',?_,?_,h₁,h₂⟩
  · obtain ⟨R,δ,σ,hδ,hσ,hb,hr,hs,hd,he,hh⟩ := hP.weak
    exact ⟨fun i => ‖u i‖,R,δ,σ,hδ,hσ,hb,hr,fun i _ => norm_nonneg _,hs,hd,he,hh⟩
  · obtain ⟨R,δ,σ,hδ,hσ,hb,hr,hs,hd,he,hh⟩ := hQ.weak
    exact ⟨fun i => ‖w i‖,R,δ,σ,hδ,hσ,hb,hr,fun i _ => norm_nonneg _,hs,hd,he,hh⟩

#print axioms full_steps
end Closing.StripPeriodic
