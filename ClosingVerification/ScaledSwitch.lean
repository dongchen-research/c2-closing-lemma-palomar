module

public import ClosingVerification.SwitchCapture
public import ClosingVerification.PerturbImplicitLift

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Equations (5.3) and (5.4) in the extended switch solve. The observed
scalar equation includes the scalar clock residual. This row operation
leaves the zero set unchanged and gives the fixed comparison row. -/
noncomputable section
open Filter Set Topology Function Metric
namespace Closing.StripDomain
open Angular Local Local.Escape Local.Escape.FilterData Mixed Center Global StripPeriodic Local.Split StripOrbit Filtration Carry
open Fold Fold.Nominal PerturbImplicit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    {e : Extension a p C} {g : Global.Diff}

abbrev DataPoint := Arguments × Unknown
def aim (x : Arguments) : DataPoint := (x,0,0)

structure Functions (e : Extension a p C) (g : Global.Diff) where
  o : Angular.V
  h : ℝ
  pRate : ℝ
  qRate : ℝ
  t : ℝ
  L : Left → Left
  U : Right → Right
  P : VP → VP
  Q : VQ → VQ

namespace Functions
variable (m : Functions e g)

def lift (x : DataPoint) : Unknown := unscale e g m.o m.h x.2
def pArgs (x : DataPoint) : VP :=
  (m.L x.1.2.1,unpackP (s^4) (m.lift x).1 (m.lift x).2)
def qArgs (x : DataPoint) : VQ :=
  ((zRead (m.U x.1.2.2).1,(m.U x.1.2.2).2),unpackQ (s^4) (m.lift x).1 (m.lift x).2)
def first (x : DataPoint) := m.P (m.pArgs x)
def second (x : DataPoint) := m.Q (m.qArgs x)
def clocks (x : DataPoint) :=
  (((m.lift x).1.1-(m.first x).1.1)/m.h,
    m.h⁻¹ • ((m.lift x).1.2.1-(m.second x).1.1.ofLp))
def switchInput (x : DataPoint) := ((m.lift x).1,(m.first x).1.2)
def equations (x : DataPoint) : DataPoint :=
  (x.1,PerturbImplicit.pack (1-(m.first x).2.1/m.pRate-x.1.1+(m.clocks x).1,
    (m.clocks x).1,(m.clocks x).2,
    (m.h^2)⁻¹ • (e.full g (m.switchInput x)-(m.second x).1.2)),
    m.h⁻¹ • ((m.lift x).2-e.aux g (m.switchInput x)))
def output (x : DataPoint) : Ends :=
  ((m.second x).2.1/m.qRate,m.t⁻¹ • (m.second x).2.2,m.t⁻¹ • (m.first x).2.2)

structure Fits (x : DataPoint) (P : VP) (Q : VQ) : Prop where
  switch : Match e g P Q (m.lift x).1 (m.lift x).2
  pEnd : (m.first x).1 = P.1
  qEnd : (m.second x).1 = Q.1
  scalar : x.1.1 = 1-(m.first x).2.1/m.pRate

variable {m}
theorem Fits.zero {x : DataPoint} {P : VP} {Q : VQ} (h : m.Fits x P Q) :
    m.equations x = aim x.1 := by
  have hp := h.pEnd
  have hq := h.qEnd
  have hz : (m.lift x).1.2.1 = Q.1.1.ofLp := congrArg (fun y : Concrete.Z => y.ofLp) h.switch.plane
  have hc : m.clocks x = (0,0) := by
    simp only [clocks,hp,hq,h.switch.clock,hz,sub_self,zero_div,smul_zero]
  have ha : (m.lift x).2 = e.aux g (m.switchInput x) := by
    rw [switchInput,hp]
    exact h.switch.auxiliary
  have hb : (m.second x).1.2 = e.full g (m.switchInput x) := by
    rw [switchInput,hq,hp]
    exact h.switch.remaining
  simp only [equations,aim,← h.scalar,hc,ha,hb,sub_self,add_zero,smul_zero]
  exact Prod.ext rfl (Prod.ext (map_zero PerturbImplicit.pack) rfl)
end Functions

def terminal {S U : Type} {k : ℕ} (F : S × U → Saddle.Path k S U) (x : S × U) :=
  ((F x (Fin.last k)).1,(F x 0).2)

theorem terminal_eval {S U : Type} {k : ℕ} {F : S × U → Saddle.Path k S U}
    {x : ℕ → S × U} (h : F ((x 0).1,(x k).2) = fun j => x j.val) :
    terminal F ((x 0).1,(x k).2) = ((x k).1,(x 0).2) := by
  rw [terminal,h]; rfl

theorem Functions.actual {m : Functions e g} {x : DataPoint}
    {n k : ℕ} {u : ℕ → VP} {w : ℕ → VQ}
    (hm : Match e g (u n) (w k) (m.lift x).1 (m.lift x).2)
    (hp : m.P ((u 0).1,(u n).2) = ((u n).1,(u 0).2))
    (hq : m.Q ((w 0).1,(w k).2) = ((w k).1,(w 0).2))
    (hL : m.L x.1.2.1 = (u 0).1)
    (hU : m.U x.1.2.2 = ((w 0).1.1.ofLp,(w 0).1.2))
    (hy : x.1.1 = 1-(u 0).2.1/m.pRate) :
    m.equations x = aim x.1 ∧
    m.output x = ((w 0).2.1/m.qRate,m.t⁻¹ • (w 0).2.2,m.t⁻¹ • (u 0).2.2) := by
  have hp' : m.first x = ((u n).1,(u 0).2) := by
    rw [first,pArgs,hL,← hm.pData,hp]
  have hq' : m.second x = ((w k).1,(w 0).2) := by
    rw [second,qArgs,hU,← hm.qData]
    exact hq
  have hf : m.Fits x (u n) (w k) :=
    ⟨hm,by rw [hp'],by rw [hq'],by rw [hp']; exact hy⟩
  exact ⟨hf.zero,by rw [output,hp',hq']⟩

#print axioms Functions.actual
end Closing.StripDomain
