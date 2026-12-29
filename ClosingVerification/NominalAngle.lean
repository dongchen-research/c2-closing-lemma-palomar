module

public import ClosingVerification.LocalMaps
public import ClosingVerification.ResponsePhase
public import Mathlib.NumberTheory.Niven
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The concrete 3-4-5 rotation after the sign of the scalar
clock is removed. The phase is measured in turns. -/
noncomputable section
namespace Closing.Local
open Real Angular
def phase : ℝ := arccos (3/5) / (2*π)

theorem phase_irrational : Irrational phase := by
  intro h
  obtain ⟨a,ha⟩ := h
  have hp : arccos (3/5) = ((2*a : ℚ) : ℝ)*π := by
    unfold phase at ha
    have he := (eq_div_iff (by positivity : 2 * π ≠ 0)).mp ha
    push_cast
    linarith only [he]
  have hc : cos (arccos (3/5)) = 3/5 := cos_arccos (by norm_num) (by norm_num)
  have hn := niven ⟨_,hp⟩ ⟨3/5,by rw [hc]; norm_num⟩
  rw [hc] at hn
  norm_num at hn

theorem turn_value :
    (AddCircle.toCircle (phase : Rotation.Direction) : ℂ) =
      (3:ℂ)/5 + (4:ℂ)/5*Complex.I := by
  have ht : 2*π/1 * phase = arccos (3/5) := by
    unfold phase
    rw [div_one,mul_div_cancel₀ _ (by positivity)]
  have hs : sin (arccos (3/5)) = 4/5 := by
    rw [sin_arccos,show (1:ℝ) - (3/5)^2 = (4/5)^2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [AddCircle.toCircle_apply_mk,ht,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_sin,
    ← Complex.ofReal_cos,hs,cos_arccos (by norm_num) (by norm_num)]
  push_cast
  rfl

theorem angle_step (a : Rotation.Direction) :
    (System.angles (a + phase)).val = -rotInv (System.angles a).val := by
  funext i
  fin_cases i <;> simp [System.angles,System.coordinates,AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_add,turn_value,rotInv,Complex.mul_re,Complex.mul_im] <;> ring

theorem angle_power (k : ℕ) :
    (System.angles (k • (phase : Rotation.Direction))).val =
      (fun z => -rotInv z)^[k] e := by
  induction k with
  | zero =>
    funext i
    fin_cases i <;> simp [System.angles,System.coordinates,AddCircle.homeomorphCircle_apply,e]
  | succ k ih =>
    rw [add_smul,one_smul,angle_step,ih,Function.iterate_succ_apply']

#print axioms phase_irrational
#print axioms angle_power
end Closing.Local

