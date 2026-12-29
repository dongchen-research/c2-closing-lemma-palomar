module

public import ClosingVerification.ActualClockFrame
public import ClosingVerification.StripEntrances

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Agreement of the normalized maps with the two actual path equations
on any prescribed pair of compact windows. -/
noncomputable section
namespace Closing.Local.Split
open scoped Manifold ContDiff
open Filter Topology Set Angular Escape Escape.FilterData Global Saddle Saddle.GraphGrowth
open Mixed.Frame
set_option maxHeartbeats 1400000

variable {s : Formulas} {f : Global.Diff} {c : Mixed.Frame f}
    {L U : Set Model} {F G : Global.Diff → Model → Model}
    {e : Global.Diff → VP ≃ VP} {m : Global.Diff → VQ ≃ VQ}

def Changed {α : Type} (T : α ≃ α) (g : α → α) (x : α) := T (g (T.symm x))

structure Agrees (c : Mixed.Frame f) (g : Global.Diff) (L V : Set Model)
    (P : VP → VP) (Q : VQ → VQ) : Prop where
  p : ∀ x ∈ L, atP (c.P g (localMap false false g ((c.P g).symm x))) = P (atP x)
  q : ∀ x ∈ V, atQ (c.Q g (localMap true true (reverseDiff g) ((c.Q g).symm x))) = Q (atQ x)

theorem agreement (hL : IsCompact L) (hU : IsCompact U) (ho : OnWindows s L U F G)
    (hq : RegularAt f (fun q => ⇑(c.Q q).symm))
    (ep : ∀ q x, atP (c.P q x) = e q (atP x))
    (eq : ∀ q x, atQ (c.Q q x) = m q (atQ x)) :
    ∀ᶠ g : Global.Diff in 𝓝 f, Agrees c g L (s.step 3 '' U)
      (Changed (e g) (pStep F g)) (Changed (m g) (qStep G g)) := by
  obtain ⟨W,V,hW,hV,iW,iV,heq⟩ := ho
  have h₃ : ∀ᶠ g in 𝓝 f, ∀ x ∈ L, (c.P g).symm x ∈ W := by
    apply hL.eventually_forall_of_forall_eventually
    intro x hx
    exact (c.P_reg x).value (hW.mem_nhds (by change (c.P f).symm x ∈ W; rw [c.P_id]; exact iW hx))
  have h₄ : ∀ᶠ g in 𝓝 f, ∀ x ∈ s.step 3 '' U, (c.Q g).symm x ∈ V := by
    apply (hU.image (s.step 3).continuous).eventually_forall_of_forall_eventually
    intro x hx
    exact (hq x).value (hV.mem_nhds (by change (c.Q f).symm x ∈ V; rw [c.Q_id]; exact iV hx))
  filter_upwards [h₃,h₄] with g hw hv
  constructor
  · intro x hx
    have hy : (e g).symm (atP x) = atP ((c.P g).symm x) := by
      apply (e g).injective
      rw [Equiv.apply_symm_apply,← ep,Equiv.apply_symm_apply]
    rw [Changed,hy,pStep,atP.symm_apply_apply,(heq g).1 (hw x hx),ep]
  · intro x hx
    have hy : (m g).symm (atQ x) = atQ ((c.Q g).symm x) := by
      apply (m g).injective
      rw [Equiv.apply_symm_apply,← eq,Equiv.apply_symm_apply]
    rw [Changed,hy,qStep,atQ.symm_apply_apply,(heq g).2 (hv x hx),eq]

variable {g : Global.Diff} {P : VP → VP} {Q : VQ → VQ}
theorem Agrees.planes (ha : Agrees c g L U P Q) (hp : Invariant P) (hq : Invariant Q) :
    StripPeriodic.Invariant c g L U := by
  constructor
  · intro x hx hz
    have hy := (hp (atP x)).2.2.1.mpr hz
    rw [← ha.p x hx] at hy
    exact hy
  · intro x hx hz
    have hy := (hq (atQ x)).2.2.1.mpr hz
    rw [← ha.q x hx] at hy
    exact hy

#print axioms agreement
#print axioms Agrees.planes
end Closing.Local.Split
