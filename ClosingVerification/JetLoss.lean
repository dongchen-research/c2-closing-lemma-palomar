module

public import ClosingVerification.JetIdent
public import ClosingVerification.JetScale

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


namespace Functions
theorem quad_identity (hi : IdentityAt e g m.o m.h θ ρ k j)
    (hf : DifferentiableAt ℝ (e.full g) (m.o,0)) (x : DataPoint) :
    m.quadLoss (Window.jet j) x =
      blow (e.full g-e.full (nominal a p)) (m.o,0) m.h (m.lifted x) +
      fderiv ℝ (e.full g-e.full (nominal a p)) (m.o,0) (m.axisTail x) -
      m.pTail x - m.qTail x := by
  have hh := hi.nonzero
  have h₁ : (m.o,0) + m.h • m.lifted x = (m.o + m.h • x.2.1, m.h^2 • m.pTail x) := by
    refine Prod.ext rfl ?_
    simp only [lifted,Prod.snd_add,Prod.smul_snd,zero_add,smul_smul,sq]
  rw [quadLoss,m.switchInput_eq hh,blow,diff_apply hf,Pi.sub_apply,Pi.sub_apply,h₁,
    e.full_reference,e.full_reference,sub_zero,square_expansion]
  rw [show e.full g (m.o,0) = e.scalar g m.o from rfl]
  simp only [qTail,smul_add,smul_sub,← hi.value,← hi.linear]
  simp only [smul_smul]
  simp only [show (m.h ^ 2)⁻¹ * m.h = m.h⁻¹ by field_simp,inv_mul_cancel₀ (pow_ne_zero 2 hh),
    inv_mul_cancel₀ hh,one_smul,show m.h*m.h=m.h^2 from (sq _).symm]
  abel

theorem glu_identity (hh : m.h ≠ 0) (x : DataPoint) :
    m.gluLoss x =
      (0: Aux) - (m.h • blow (e.aux g-e.aux (nominal a p)) (m.o,0) m.h (m.lifted x) +
        fderiv ℝ (e.aux g-e.aux (nominal a p)) (m.o,0) (m.lifted x)) := by
  rw [gluLoss,m.switchInput_eq hh,blow,Pi.sub_apply,Pi.sub_apply,e.aux_reference,e.aux_reference]
  change auxMap (s^4) x.2.1 - _ =
    0 - (m.h • (m.h^2)⁻¹ •
      ((e.aux g ((m.o,0) + m.h • m.lifted x) - (auxBase + auxMap (s^4) (m.o+m.h • x.2.1))) -
      ((e.aux g (m.o,0) - (auxBase + auxMap (s^4) m.o)) + m.h • _)) + _)
  rw [smul_smul,show m.h*(m.h^2)⁻¹ = m.h⁻¹ by field_simp,map_add,map_smul]
  simp only [smul_add,smul_sub,inv_smul_smul₀ hh]
  abel

#print axioms quad_identity
#print axioms glu_identity
end Functions
end Closing.StripDomain
