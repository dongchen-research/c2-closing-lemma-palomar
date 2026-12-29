module

public import ClosingVerification.SwitchLoss
public import ClosingVerification.StripObservedSeed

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

theorem square_expansion (d : Switch.Data Δ) (o y : Angular.V) (h : ℝ) :
    d.system.G (o+h • y) =
      d.system.G o + h • fderiv ℝ d.system.G o y + h^2 • d.system.G y := by
  rw [(d.system.derivative d.symm _).fderiv]
  change d.system.G (o + h • y) = d.system.G o + h • d.system.B o y + h^2 • d.system.G y
  funext i
  simp only [System.G,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [show d.system.B y o = d.system.B o y from d.symm y o]
  ring

abbrev InSpace := Angular.V × Angular.Y
namespace Functions
variable (m)
def pTail (x : DataPoint) := (m.h^2)⁻¹ • (m.first x).1.2
def qTail (x : DataPoint) := (m.h^2)⁻¹ • (m.second x).1.2
def lifted (x : DataPoint) : InSpace := (x.2.1,m.h • m.pTail x)
def axisTail (x : DataPoint) : InSpace := (0,m.pTail x)

theorem switchInput_eq (hh : m.h ≠ 0) (x : DataPoint) :
    m.switchInput x = (m.o,0) + m.h • m.lifted x := by
  refine Prod.ext rfl ?_
  simp only [switchInput,lifted,pTail,Prod.snd_add,Prod.smul_snd,zero_add,smul_smul]
  rw [← mul_assoc,←sq,mul_inv_cancel₀ (pow_ne_zero 2 hh),one_smul]

variable {m}

theorem restrict_first {F : InSpace → Angular.Y} {o : Angular.V}
    (hf : DifferentiableAt ℝ F (o,0)) (v : Angular.V) :
    fderiv ℝ (fun y => F (y,0)) o v = fderiv ℝ F (o,0) (v,0) := by
  let I := ContinuousLinearMap.inl ℝ Angular.V Angular.Y
  exact congrArg (fun L : Angular.V →L[ℝ] Angular.Y => L v)
    (hf.hasFDerivAt.comp o I.hasFDerivAt).fderiv

theorem diff_apply (hf : DifferentiableAt ℝ (e.full g) (m.o,0)) (x : DataPoint) :
    fderiv ℝ (e.full g-e.full (nominal a p)) (m.o,0) (m.lifted x) =
      fderiv ℝ (e.scalar g) m.o x.2.1 - fderiv ℝ d.system.G m.o x.2.1 +
      m.h • fderiv ℝ (e.full g-e.full (nominal a p)) (m.o,0) (m.axisTail x) := by
  have hn := Center.first_diff (e.full_regular (m.o,0)).smooth.self_of_nhds
  have hx : m.lifted x = (x.2.1,0)+m.h • m.axisTail x := by
    simp [lifted,axisTail,Prod.smul_mk]
  rw [hx,map_add,map_smul]
  congr 1
  rw [fderiv_sub hf hn]
  change fderiv ℝ (e.full g) (m.o,0) (x.2.1,0) - fderiv ℝ (e.full (nominal a p)) (m.o,0) (x.2.1,0) = _
  rw [←restrict_first hf,←restrict_first hn]
  change fderiv ℝ (e.scalar g) m.o x.2.1 - fderiv ℝ (e.scalar (nominal a p)) m.o x.2.1 = _
  rw [e.scalar_reference]

#print axioms diff_apply
end Functions
end Closing.StripDomain
