module

public import ClosingVerification.DataMaps
public import ClosingVerification.PassageNormalizedJet

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
noncomputable section
open Filter Set Topology Function Metric
open scoped NNReal
namespace Closing.StripDomain
open Angular Local Local.Escape Mixed Center Global StripPeriodic Local.Split
open Fold Fold.Nominal Saddle Passage
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

variable {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} {β γ r h M T B : ℝ} {ε : ℝ≥0} {x : DataPoint}

def need (B : ℝ) := 2 + 2 * B + 2 * B * B

theorem affine_ends (a : X × Angular.Y) (w : ℝ × W)
    (A : DataPoint →L[ℝ] X × Angular.Y) (U : DataPoint →L[ℝ] ℝ × W)
    (hb : 0 < β) (hb' : β ≤ 1) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hr : |r| ≤ γ^n) (hh : |h| ≤ 2 * β^n)
    (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (ha : ‖a‖ ≤ B) (hw : ‖w‖ ≤ B)
    (hA : ‖A‖ ≤ B) (hU : ‖U‖ ≤ B) (hf : |w.1| ≤ 2 * β^n)
    (hm : need B ≤ M) (hT : 16 * M ≤ T) (he : (ε:ℝ) ≤ 1/8) :
    BoxForm.AffineEnds (fun y => a+r • A y) (fun y => w+h • U y) x n β γ T M ε := by
  have h₀ : 0 ≤ B := zero_le_one.trans hB
  have h₁ : 0 ≤ M := (by unfold need; positivity : 0 ≤ need B).trans hm
  have h₂ : 0 ≤ T := by linarith
  have h₃ := (U.le_of_opNorm_le hU x).trans (mul_le_mul_of_nonneg_left hx h₀)
  have h₄ := (A.le_of_opNorm_le hA x).trans (mul_le_mul_of_nonneg_left hx h₀)
  have h₅ : |h| ≤ 2 := hh.trans (by linarith [pow_le_one₀ hb.le hb' (n := n)])
  have h₆ := hr.trans (pow_le_one₀ hg.le hg')
  obtain ⟨_,hds,h₇⟩ := affine_jet A a r x
  obtain ⟨_,hdu,h₈⟩ := affine_jet U w h x
  unfold need at hm
  refine ⟨by fun_prop,by fun_prop,?_,?_,?_,?_,?_,?_⟩
  · have hs := (norm_add_le a (r • A x)).trans (add_le_add ha (show ‖r • A x‖ ≤ B*B by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) h₆).trans h₄))
    have hu := (norm_add_le w (h • U x)).trans (add_le_add hw (show ‖h • U x‖ ≤ 2*(B*B) by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul h₅ h₃ (norm_nonneg _) (by norm_num)))
    linarith only [hm,hs,hu,hT,mul_le_mul_of_nonneg_right he h₂,h₀,sq_nonneg B]
  · rw [j1,hds,norm_smul,Real.norm_eq_abs,mul_comm M]
    exact mul_le_mul hr (hA.trans (by nlinarith)) (norm_nonneg _) (by positivity)
  · rw [j1,hdu,norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul hh hU (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · change |w.1+h*(U x).1| ≤ _
    have hl : |(U x).1| ≤ B*B := by
      rw [←Real.norm_eq_abs];exact (le_max_left _ _).trans h₃
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add hf (mul_le_mul hh hl (abs_nonneg _) (by positivity))).trans ?_
    rw [mul_right_comm (2:ℝ) (β^n),←add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · change ‖LinkRound.second _ x‖ = 0
    rw [h₇,NormJet.normZero₂]
  · change ‖LinkRound.second _ x‖ = 0
    rw [h₈,NormJet.normZero₂]

#print axioms affine_ends
end Closing.StripDomain
