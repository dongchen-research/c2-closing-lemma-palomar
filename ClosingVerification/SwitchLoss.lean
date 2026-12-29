module

public import ClosingVerification.AuxMap
public import ClosingVerification.PerturbImplicitAugment

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Exact decomposition of the normalized defect. In particular, the
scalar residual includes the scalar clock row and the final inverse scale
uses the first, rather than the second, saddle modulus. -/
noncomputable section
open Filter Set Topology Function Metric
namespace Closing.StripDomain
open Angular Local Local.Escape Mixed Center Global StripPeriodic Local.Split
open Fold Fold.Nominal PerturbImplicit PerturbArc
set_option maxHeartbeats 1500000

def projection : Arguments →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
def comparison {Δ : ℝ} (d : Switch.Data Δ) (φ : Switch.Params) (s U : ℝ) (z : Direction) :=
  PerturbImplicit.full d φ s (load projection) (auxMap (s^4)) (bias s U z φ)

theorem comparison_eq {Δ : ℝ} (d : Switch.Data Δ) (φ : Switch.Params) (s U : ℝ)
    (z : Direction) (x : DataPoint) :
    comparison d φ s U z x = (x.1,PerturbImplicit.pack
      ((1-s^4)*(Local.X₀ x.2.1+s^4*Local.X₁ x.2.1)-x.1.1+s^5*U,x.2.1.1-1,
      x.2.1.2.1-(1+s^9*φ.2.2) • z.val,
      d.system.G x.2.1 + s^9 • (φ.1+d.ι φ.2.1 x.2.1)),x.2.2-auxMap (s^4) x.2.1) := by
  let q := x.2.1
  have he : linearPart d φ s q =
      PerturbImplicit.pack ((1-s^4)*(X q+s^4*Xone q),q.1,q.2.1,s^9 • d.ι φ.2.1 q) := rfl
  have he' : embed (d.system.G q) = PerturbImplicit.pack (0,0,0,d.system.G q) := rfl
  have he'' : load projection x.1 = PerturbImplicit.pack (-x.1.1,0,0,0) := rfl
  change (x.1,linearPart d φ s q + embed (d.system.G q) + load projection x.1 + bias s U z φ,
      x.2.2-auxMap (s^4) q) = _
  rw [he,he',he'',bias]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  dsimp only
  rw [← map_add,← map_add,← map_add]
  apply congrArg PerturbImplicit.pack
  simp only [Prod.mk_add_mk,add_zero,zero_add,sub_eq_add_neg,smul_add]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  unfold q
  abel

namespace Functions
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    {e : Extension a p C} {g : Global.Diff}
    (m : Functions e g)

def clockLoss (x : DataPoint) := 1-(m.first x).1.1/m.h
def tLoss (x : DataPoint) := (m.pArgs x).2.1/m.h-(m.first x).2.1/m.pRate
def vLoss (x : DataPoint) := (m.second x).2.1/m.qRate-(m.qArgs x).2.1/m.h
def planeLoss (z : Direction) (ρ : ℝ) (x : DataPoint) :=
  (1+s^9*ρ) • z.val - m.h⁻¹ • (m.second x).1.1.ofLp
def gluLoss (x : DataPoint) :=
  auxMap (s^4) x.2.1 - m.h⁻¹ • (e.aux g (m.switchInput x) - e.aux g (m.o,0))
def quadLoss (φ : Switch.Params) (x : DataPoint) :=
  (m.h^2)⁻¹ • (e.full g (m.switchInput x)-(m.second x).1.2) -
    (d.system.G x.2.1 + s^9 • (φ.1+d.ι φ.2.1 x.2.1))

def loss (z : Direction) (φ : Switch.Params) (x : DataPoint) : DataPoint :=
  (0,PerturbImplicit.pack (m.clockLoss x + m.tLoss x,m.clockLoss x,
    m.planeLoss z φ.2.2 x,m.quadLoss φ x),m.gluLoss x)

theorem loss_eq {z : Direction} {φ : Switch.Params} {U : ℝ}
    (ho : m.o.1 = 0) (hz : m.o.2.1 = 0) (hh : m.h ≠ 0)
    (hu : (Local.physical (s^4) m.o).2.2.1 / m.h = -(s^5*U)) (x : DataPoint) :
    m.equations x - comparison d φ s U z x = m.loss z φ x := by
  have hi : (m.lift x).1 = m.o + m.h • x.2.1 := rfl
  have ht : (m.pArgs x).2.1 / m.h =
      -(s^5*U) + (x.2.1.1-(1-s^4)*(Local.X₀ x.2.1+s^4*Local.X₁ x.2.1)) := by
    change (Local.physical _ (m.lift x).1).2.2.1 / _ = _
    rw [hi,physical_linear,Prod.snd_add,Prod.snd_add,Prod.fst_add,Prod.smul_snd,
      Prod.smul_snd,Prod.smul_fst,smul_eq_mul,add_div,hu,mul_div_cancel_left₀ _ hh]
    rfl
  have hc : (m.clocks x).1 = x.2.1.1 - (m.first x).1.1 / m.h := by
    simp only [clocks,hi,Prod.fst_add,ho,zero_add,Prod.smul_fst,smul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ hh]
  have hp : (m.clocks x).2 = x.2.1.2.1 - m.h⁻¹ • (m.second x).1.1.ofLp := by
    simp only [clocks,hi,Prod.snd_add,Prod.fst_add,hz,zero_add,Prod.smul_snd,Prod.smul_fst,
      smul_sub,inv_smul_smul₀ hh]
  rw [comparison_eq,equations,loss,Prod.mk_sub_mk,sub_self x.1,Prod.mk_sub_mk,← map_sub]
  refine Prod.ext rfl (Prod.ext (congrArg PerturbImplicit.pack ?_) ?_)
  · simp only [Prod.mk_sub_mk,clockLoss,tLoss,ht,hc,hp,planeLoss,quadLoss]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by abel) rfl))
  · change m.h⁻¹ • (e.aux g (m.o,0) + m.h • x.2.2 - e.aux g (m.switchInput x)) -
      (x.2.2 - auxMap (s^4) x.2.1) = _
    rw [gluLoss,smul_sub,smul_add,inv_smul_smul₀ hh,smul_sub]
    abel

theorem out_eq {V : ℝ} (hh : m.h ≠ 0)
    (hv : (Local.physical (s^4) m.o).2.2.2 0 / m.h = s^5*V) (x : DataPoint) :
    (m.output x).1 - ((Local.physical (s^4) x.2.1).2.2.2 0+s^5*V) = m.vLoss x := by
  have he : (m.qArgs x).2.1/m.h = (Local.physical (s^4) x.2.1).2.2.2 0+s^5*V := by
    change (Local.physical _ (m.o+m.h • x.2.1)).2.2.2 0 / m.h = _
    simp only [physical_linear,Prod.snd_add,Pi.add_apply,Prod.smul_snd,Pi.smul_apply,
      smul_eq_mul,add_div,hv,mul_div_cancel_left₀ _ hh]
    exact add_comm _ _
  rw [vLoss,he];rfl

#print axioms loss_eq
#print axioms out_eq
end Functions
end Closing.StripDomain
