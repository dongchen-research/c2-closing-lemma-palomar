module

public import ClosingVerification.JetEstimate

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

noncomputable section
open Filter Set Topology Function Metric
namespace Closing.StripDomain
open Angular Local Local.Escape Mixed Center Global StripPeriodic Local.Split
open Fold Fold.Nominal PerturbImplicit StripObserved
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    {e : Extension a p C} {g : Global.Diff}
    {k : ℕ} {θ ρ : ℝ} {j : StripStep.Entry} {m : Functions e g}

variable {M ε : ℝ} {x : DataPoint}

namespace Functions

structure LocalBounds (m : Functions e g) (j : StripStep.Entry) (x : DataPoint) (ε : ℝ) : Prop where
  clock : NormJet m.clockLoss x ε
  plane : NormJet (m.planeLoss (System.angles (Window.z j)) (Window.jet j).2.2) x ε
  input : NormJet m.tLoss x ε
  output : NormJet m.vLoss x ε
  left : NormJet m.pTail x ε
  right : NormJet m.qTail x ε
  first : NormJet (fun y => m.t⁻¹ • (m.first y).2.2) x ε
  second : NormJet (fun y => m.t⁻¹ • (m.second y).2.2) x ε

def reference (d : Switch.Data Δ) (s : ℝ) (j : StripStep.Entry) :=
  comparison d (Window.jet j) s (Window.U j) (System.angles (Window.z j))

theorem total (hi : IdentityAt e g m.o m.h θ ρ k j)
    (hM : 1 ≤ M) (hε : ε ≤ 1) (hx : ‖x‖ ≤ M) (ho : ‖m.o‖ ≤ 1) (ht : |m.h| ≤ 1)
    (hf : ∀ y ∈ closedBall (0:InSpace) (1+M), NormJet (e.full g-e.full (nominal a p)) y ε)
    (ha : ∀ y ∈ closedBall (0:InSpace) (1+M), NormJet (e.aux g-e.aux (nominal a p)) y ε)
    (hc : LocalBounds m j x ε) :
    Error m.equations (reference d s j) x (ε * margin M) ∧
    Error m.output (read s (Window.W j)) x (ε * margin M) := by
  obtain ⟨hq,hg⟩ := bounds hi hM hε hx ho ht hf ha hc.left hc.right
  have he := hc.clock.nonneg
  have h₀ : ε ≤ ε * cost M := le_mul_of_one_le_right he
    (one_le_two.trans (positive_cost hM))
  have h₁ := mul_le_mul_of_nonneg_left (positive_margin hM) he
  have h₂ : ε+ε ≤ ε * cost M := by
    rw [←mul_two]; exact mul_le_mul_of_nonneg_left (positive_cost hM) he
  have hp := ((((hc.clock.add hc.input).mono h₂).pair ((hc.clock.mono h₀).pair
    ((hc.plane.mono h₀).pair hq))).post PerturbImplicit.pack)
  have hs : ‖PerturbImplicit.pack‖ * (ε*cost M) ≤ ε * margin M := by
    unfold margin
    linarith only [he.trans h₀]
  have hl : NormJet (m.loss (System.angles (Window.z j)) (Window.jet j)) x (ε * margin M) :=
    (NormJet.zero x (he.trans (h₀.trans h₁))).pair ((hp.mono hs).pair (hg.mono h₁))
  refine ⟨hl.error (m.loss_eq hi.zeroP hi.zeroQ hi.nonzero hi.input)
    (PerturbImplicit.full_smooth _ _ _ _ _ _).contDiffAt,?_⟩
  have hu := (hc.output.pair (hc.second.pair hc.first)).mono (h₀.trans h₁)
  refine hu.error ?_ ?_
  · intro y
    refine Prod.ext (m.out_eq hi.nonzero hi.output y) (Prod.ext ?_ ?_)
    · exact sub_zero _
    · exact sub_zero _
  · rw [show (read s (Window.W j) : DataPoint → Ends) =
        fun y => readD (F := Aux) s y + (s^5*Window.W j,0,0) from funext (read_eq _ _)]
    exact (readD (F := Aux) s).contDiff.contDiffAt.add contDiffAt_const

#print axioms total
end Functions
end Closing.StripDomain
