module

public import ClosingVerification.SwitchLoss
public import ClosingVerification.NormJet
public import ClosingVerification.EuclideanClock

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
noncomputable section
open Filter Set Topology Function Metric
namespace Closing.StripDomain
open Angular Local Local.Escape Mixed Center Global StripPeriodic Local.Split
open Fold Fold.Nominal
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {u : E → F} {M ε : ℝ}

def of_linear [FiniteDimensional ℝ E] (f : E → F)
    (hf : ∀ (x y : E) (t : ℝ), f (x+t • y) = f x + t • f y) : E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap {
    toFun := f
    map_add' := fun x y => by simpa using hf x y 1
    map_smul' := fun t x => by
      have h : f 0 = 0 := by simpa using (hf 0 0 1).symm
      simpa [h] using hf 0 x t }

def dataP (s : ℝ) : Unknown →L[ℝ] ℝ × Clock × Angular.Y := of_linear
  (fun y : Unknown => unpackP (s^4) y.1 y.2) (by
    intro x y t
    simp only [unpackP,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,physical_linear,
      Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul]
    exact Prod.ext rfl (Prod.ext rfl (cons_linear _ _ _ _ _)))

def dataQ (s : ℝ) : Unknown →L[ℝ] ℝ × ℝ × Angular.Y := of_linear
  (fun y : Unknown => unpackQ (s^4) y.1 y.2) (by
    intro x y t
    simp only [unpackQ,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,physical_linear,
      Prod.mk_add_mk,Prod.smul_mk,Pi.add_apply,Pi.smul_apply])

def viewQ : Fold.Right →L[ℝ] Concrete.Z × Angular.Y :=
  of_linear (fun x : Fold.Right => (zRead x.1,x.2)) (by intro x y t; rfl)

def projP : DataPoint →L[ℝ] Fold.Left :=
  (ContinuousLinearMap.fst ℝ Fold.Left Fold.Right).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.fst ℝ Arguments Unknown))
def projQ : DataPoint →L[ℝ] Fold.Right :=
  (ContinuousLinearMap.snd ℝ Fold.Left Fold.Right).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.fst ℝ Arguments Unknown))
def projU : DataPoint →L[ℝ] Unknown := ContinuousLinearMap.snd ℝ Arguments Unknown

theorem affine_jet (A : E →L[ℝ] F) (b : F) (r : ℝ) (x : E) :
    ContDiffAt ℝ 2 (fun z => b + r • A z) x ∧
    fderiv ℝ (fun z => b + r • A z) x = r • A ∧
    LinkRound.second (fun z => b + r • A z) x = 0 := by
  have h : fderiv ℝ (fun z => b+r • A z) = fun _ => r • A :=
    funext fun z => ((A.hasFDerivAt.const_smul r).const_add b).fderiv
  refine ⟨contDiffAt_const.add (contDiffAt_const.smul A.contDiff.contDiffAt),congrFun h x,?_⟩
  rw [LinkRound.second,h];simp

theorem affine_small (A : E →L[ℝ] F) (b : F) (r : ℝ) (hM : 1 ≤ M)
    (hx : ‖x‖ ≤ M) (hb : ‖b‖ ≤ ε) (hr : |r| ≤ ε) :
    NormJet (fun z => b+r • A z) x (ε*(1+‖A‖*M)) := by
  obtain ⟨hs,hd,h₂⟩ := affine_jet A b r x
  have he := (norm_nonneg _).trans hb
  have hm := zero_le_one.trans hM
  refine ⟨hs,?_,?_,?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,mul_add,mul_one]
    exact add_le_add hb (mul_le_mul hr (A.le_opNorm x |>.trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (norm_nonneg _) he)
  · rw [hd,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hr ((le_mul_of_one_le_right (norm_nonneg _) hM).trans
      (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _) he
  · rw [h₂,NormJet.normZero₂ E F]; positivity

#print axioms affine_small
end Closing.StripDomain
