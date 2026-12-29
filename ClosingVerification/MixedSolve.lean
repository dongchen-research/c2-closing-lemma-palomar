module

public import ClosingVerification.MixedJoint
public import ClosingVerification.CenterInverse

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Actual mixed-coordinate solve near the origin and recentering
in the complementary space used by the determinant argument. -/
noncomputable section
set_option maxHeartbeats 1800000
open Filter Topology
namespace Closing.Mixed
open Center Local Global Angular
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s) (C : Frame (nominal a p))

structure Solution where
  u : Global.Diff → Model → Model
  joint : Joint u (nominal a p,0)
  solves : ∀ᶠ z : Global.Diff × Model in 𝓝 (nominal a p,0),
    C.replace z.1 (u z.1 z.2) = z.2 ∧ u z.1 (C.replace z.1 z.2) = z.2
  branch : u (nominal a p) =ᶠ[𝓝 0] id
  recentered : Center.Result d (nominal a p) (measure C (s^4) u)

theorem solve : Nonempty (Solution a p C) := by
  obtain ⟨u,hu,hsol,hi⟩ := (mixed_joint a p C).inverse (frame_id a p C)
  obtain ⟨c⟩ := (centered_family a p C hi hu).recenter
  exact ⟨⟨u,hu,hsol,hi,c⟩⟩

variable {a p C}
namespace Solution
variable (c : Solution a p C)

theorem outputs :
    ∀ᶠ z : Global.Diff × Model in 𝓝 (nominal a p,0),
      let w := c.u z.1 z.2
      let y := C.read z.1 w
      w.1.1 = z.2.1.1 ∧ w.2 = z.2.2 ∧ w.1.2.2.1 = z.2.1.2.2.1 ∧
      tail w.1.2.2.2 = tail z.2.1.2.2.2 ∧
      y.1.2.1 = z.2.1.2.1 ∧ y.1.2.2.1 = z.2.1.2.2.2 0 := by
  filter_upwards [c.solves] with z hz
  have h := hz.1
  rw [Frame.replace,pack_eq] at h
  have ht := congrArg (fun x : Model => x.1.2.2.2) h
  dsimp only at ht
  have h₁ := congrArg (fun x : Model => x.1.1) h
  have h₂ := congrArg Prod.snd h
  have h₃ := congrArg (fun x : Model => x.1.2.2.1) h
  have h₄ := congrArg tail ht
  rw [tail_cons] at h₄
  have h₅ := congrArg (fun x : Model => x.1.2.1) h
  have h₆ := congrFun ht 0
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

end Solution
#print axioms solve
#print axioms Solution.outputs
end Closing.Mixed
