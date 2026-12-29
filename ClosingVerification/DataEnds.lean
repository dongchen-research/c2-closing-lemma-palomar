module

public import ClosingVerification.DataInputs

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

open scoped NNReal

namespace Functions
variable {D : Fold.Left} {E : Fold.Right} {r B M T W ω κ β γ ι : ℝ}
    {ε : ℝ≥0} {x : DataPoint}
theorem Position.ends (hp : m.Position D E r) (hs : Sizes s W B)
    (hi : IdentityAt e g m.o m.h θ ρ k j)
    (hx : ‖x‖ ≤ W) (hD : ‖D‖ ≤ 1) (hE : ‖E‖ ≤ 1)
    (ho : ‖m.origin‖ ≤ 1+‖auxBase‖) (hU : |s^5*Window.U j| ≤ 1)
    (hV : |s^5*Window.W j| ≤ 1)
    (hb : 0 < β) (hb' : β ≤ 1) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hi₀ : 0 < ι) (hi₁ : ι ≤ 1) (hr : |r| ≤ ι^k)
    (hh : |m.h| ≤ 2*β^k) (hh' : |m.h| ≤ 2*γ^k)
    (hm : need B ≤ M) (hT : 16 * M ≤ T) (he : (ε:ℝ) ≤ 1/8) :
    BoxForm.AffineEnds m.sp m.up x k β ι T M ε ∧
    BoxForm.AffineEnds m.sq' m.uq x k γ ι T M ε := by
  have hwP := ((dataP s).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left ho (norm_nonneg _)).trans hs.unP)
  have hwQ := ((dataQ s).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left ho (norm_nonneg _)).trans hs.unQ)
  have hP : ‖atP D‖ ≤ B :=
    (norm_add_le _ _).trans ((add_le_add le_rfl hD).trans hs.baseP)
  have hQ : ‖viewQ (atQ E)‖ ≤ B := by
    refine (viewQ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans hs.baseQ)
    exact (norm_add_le _ _).trans (add_le_add le_rfl hE)
  have hf : |(dataP s m.origin).1| ≤ 2 * β^k := by
    have hu : (dataP s m.origin).1 / m.h = -(s^5*Window.U j) := hi.input
    rw [(div_eq_iff hi.nonzero).mp hu,abs_mul,abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) hU).trans hh
  have hv : |(dataQ s m.origin).1| ≤ 2 * γ^k := by
    have hu : (dataQ s m.origin).1 / m.h = s^5*Window.W j := hi.output
    rw [(div_eq_iff hi.nonzero).mp hu,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hV).trans hh'
  rw [hp.sp_eq,hp.sq_eq,m.up_eq,m.uq_eq]
  exact ⟨affine_ends _ _ _ _ hb hb' hi₀ hi₁ hr hh hs.one (hx.trans hs.box) hP hwP
    hs.opP hs.LP hf hm hT he,affine_ends _ _ _ _ hg hg' hi₀ hi₁ hr hh' hs.one
    (hx.trans hs.box) hQ hwQ hs.opQ hs.LQ hv hm hT he⟩

#print axioms Position.ends
end Functions
end Closing.StripDomain
