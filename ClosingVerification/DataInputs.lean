module

public import ClosingVerification.DataAffine
public import ClosingVerification.JetTotal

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

def rev := viewQ.comp projQ
def linearP (s : ℝ) := (dataP s).comp projU
def linearQ (s : ℝ) := (dataQ s).comp projU
def atP (y : Fold.Left) := ((1,0) : Fold.Left) + y
def atQ (y : Fold.Right) := ((Local.e,0) : Fold.Right) + y
def inputBound (s W : ℝ) :=
  1 + W + ‖projP‖ + ‖rev‖ + ‖linearP s‖ + ‖linearQ s‖ +
    (‖dataP s‖ + ‖dataQ s‖)*(1+‖auxBase‖) + ‖((1,0) : Fold.Left)‖ + 1 +
    ‖viewQ‖ * (‖((Local.e,0) : Fold.Right)‖+1)
structure Sizes (s W B : ℝ) : Prop where
  one : 1 ≤ B
  box : W ≤ B
  opP : ‖projP‖ ≤ B
  opQ : ‖rev‖ ≤ B
  LP : ‖linearP s‖ ≤ B
  LQ : ‖linearQ s‖ ≤ B
  unP : ‖dataP s‖ * (1+‖auxBase‖) ≤ B
  unQ : ‖dataQ s‖ * (1+‖auxBase‖) ≤ B
  baseP : ‖((1,0) : Fold.Left)‖+1 ≤ B
  baseQ : ‖viewQ‖ * (‖((Local.e,0) : Fold.Right)‖+1) ≤ B

theorem sizes (s W : ℝ) (hw : 1 ≤ W) : Sizes s W (inputBound s W) := by
  have h₁ : 0 ≤ W := zero_le_one.trans hw
  unfold inputBound
  rw [add_mul]
  constructor <;> linarith only [h₁,norm_nonneg projP,norm_nonneg rev,norm_nonneg (linearP s),
    norm_nonneg (linearQ s),norm_nonneg ((1,0) : Fold.Left),
    (by positivity : 0 ≤ ‖dataP s‖ * (1+‖auxBase‖)),
    (by positivity : 0 ≤ ‖dataQ s‖ * (1+‖auxBase‖)),
    (by positivity : 0 ≤ ‖viewQ‖ * (‖((Local.e,0) : Fold.Right)‖+1))]

namespace Functions
variable (m)
def origin : Unknown := (m.o,e.aux g (m.o,0))
def sp (x : DataPoint) := (m.pArgs x).1
def up (x : DataPoint) := (m.pArgs x).2
def sq' (x : DataPoint) := (m.qArgs x).1
def uq (x : DataPoint) := (m.qArgs x).2

theorem up_eq : m.up = fun x => dataP s m.origin + m.h • linearP s x := by
  funext x
  change dataP s (m.origin + m.h • projU x) = _
  rw [map_add,map_smul]; rfl

theorem uq_eq : m.uq = fun x => dataQ s m.origin + m.h • linearQ s x := by
  funext x
  change dataQ s (m.origin + m.h • projU x) = _
  rw [map_add,map_smul]; rfl

variable {m} {D : Fold.Left} {E : Fold.Right} {r B M T W ω κ : ℝ} {ε : ℝ≥0} {x : DataPoint}
structure Position (m : Functions e g) (D : Fold.Left) (E : Fold.Right) (r : ℝ) : Prop where
  left : m.L = fun y => atP D + r • y
  right : m.U = fun y => atQ E + r • y

theorem Position.sp_eq (hp : m.Position D E r) :
    m.sp = fun y => atP D+r • projP y := by
  funext y
  change m.L (projP y) = _
  rw [hp.left]

theorem Position.sq_eq (hp : m.Position D E r) :
    m.sq' = fun y => viewQ (atQ E)+r • rev y := by
  funext y
  change viewQ (m.U (projQ y)) = _
  rw [hp.right,map_add,map_smul];rfl

def drift (B : ℝ) := (1+‖viewQ‖)*(1+B*B)
theorem Position.drift (hp : m.Position D E r) (hs : Sizes s W B)
    (hx : ‖x‖ ≤ W) (hD : ‖D‖ ≤ κ) (hE : ‖E‖ ≤ κ) (hr : |r| ≤ κ)
    (hd : κ * drift B ≤ ω) :
    NormJet (fun y => m.sp y - ((1,0) : Fold.Left)) x ω ∧
    NormJet (fun y => m.sq' y - viewQ ((Local.e,0) : Fold.Right)) x ω := by
  have hk := (norm_nonneg _).trans hE
  have hb := zero_le_one.trans hs.one
  have hκ := le_mul_of_one_le_right hk (show 1 ≤ 1+‖viewQ‖ by simp)
  have hv : ‖viewQ E‖ ≤ κ*(1+‖viewQ‖) :=
    (viewQ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hE (norm_nonneg _)).trans (by linarith))
  rw [hp.sp_eq,hp.sq_eq]
  have hu : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : DataPoint →L[ℝ] F)
      (b a : F), ‖A‖ ≤ B → ‖b‖ ≤ κ*(1+‖viewQ‖) →
      NormJet (fun y => a+b+r • A y-a) x ω := by
    intro F _ _ A b a ha hb'
    have ht := affine_small A b r hs.one (hx.trans hs.box) hb' (hr.trans hκ)
    have he : κ*(1+‖viewQ‖)*(1+‖A‖*B) ≤ ω := by
      unfold Functions.drift at hd
      rw [← mul_assoc] at hd
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha hb))
        (by positivity)).trans hd
    simpa only [add_assoc,add_sub_cancel_left] using ht.mono he
  refine ⟨hu projP D _ hs.opP (hD.trans hκ),?_⟩
  simp only [atQ,map_add]
  exact hu rev (viewQ E) _ hs.opQ hv

#print axioms Position.drift
end Functions
end Closing.StripDomain
