module

public import ClosingVerification.MixedSwitch
public import ClosingVerification.FiberJoint
public import ClosingVerification.FiberPerturb

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A single pair of coordinate changes is used for all visits of g.
Both maps send the original chart to the new coordinates. At the
unperturbed map they are the identity. These regularity assumptions
alone do not assert that the invariant planes have been straightened. -/
noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace Closing.Mixed
open Center Local Local.Escape Local.Escape.FilterData Global Angular

structure Frame (f : Global.Diff) where
  P : Global.Diff → Model ≃ Model
  Q : Global.Diff → Model ≃ Model
  P_id : P f = Equiv.refl _
  Q_id : Q f = Equiv.refl _
  P_reg : ∀ x, Joint (fun g x => (P g).symm x) (f,x)
  Q_reg : ∀ x, Joint (fun g x => Q g x) (f,x)

def fixed (f : Global.Diff) : Frame f where
  P _ := Equiv.refl _
  Q _ := Equiv.refl _
  P_id := rfl
  Q_id := rfl
  P_reg x := Joint.const (contDiffAt_id (n := 2) (x := x) (𝕜 := ℝ))
  Q_reg x := Joint.const (contDiffAt_id (n := 2) (x := x) (𝕜 := ℝ))

namespace Frame
variable {f : Global.Diff} (C : Frame f)

def read (g : Global.Diff) (x : Model) : Model :=
  C.Q g (localMap false true g ((C.P g).symm (prep x)))

def replace (g : Global.Diff) (x : Model) := keep x + takeQ (C.read g x)

theorem nominal_read : C.read f = Mixed.read f := by
  funext x
  rw [read,C.P_id,C.Q_id]
  rfl
end Frame

variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s) (C : Frame (nominal a p))

theorem frame_step :
    C.read (nominal a p) =ᶠ[𝓝 0] fun x => (form a p).step 2 (prep x) := by
  rw [C.nominal_read]
  exact near_step a p

theorem frame_id : C.replace (nominal a p) =ᶠ[𝓝 0] id := by
  filter_upwards [frame_step a p C] with x hx
  rw [Frame.replace,hx,replace_eq,id]

theorem nearby :
    ∀ᶠ x : Model in 𝓝 0, Joint C.read (nominal a p,x) ∧ Joint C.replace (nominal a p,x) := by
  have hz := zero_inner (form a p) (zero_lt_one.trans_le a.radius)
  filter_upwards [prep_smooth.continuous.continuousAt ((inner_open _ _ _).mem_nhds hz)] with x hx
  have h := ((a.member p).local_step a.base 2 (prep x) hx).self_of_nhds
  change nominal a p (chart false (prep x)) = chart true _ at h
  have ho : nominal a p (chart false (prep x)) ∈ north := h.symm ▸ chart_north _ _
  have hp : Joint (fun _ : Global.Diff => prep) (nominal a p,x) :=
    Joint.const (prep_smooth.contDiffAt.of_le (by decide))
  have hh : Joint (localMap false true) (nominal a p,(C.P (nominal a p)).symm (prep x)) := by
    rw [C.P_id]
    exact joint_chart false true (prep x) (nominal a p) ho
  have hr : Joint C.read (nominal a p,x) :=
    ((hp.comp (C.P_reg (prep x))).comp hh).comp (C.Q_reg _)
  have h₁ : Joint (fun _ : Global.Diff => keep) (nominal a p,x) :=
    Joint.const (keep_smooth.contDiffAt.of_le (by decide))
  have h₂ : Joint (fun _ : Global.Diff => takeQ) (nominal a p,C.read (nominal a p) x) :=
    Joint.const (takeQ_smooth.contDiffAt.of_le (by decide))
  exact ⟨hr,joint_add h₁ (hr.comp h₂)⟩

#print axioms nearby
end Closing.Mixed

