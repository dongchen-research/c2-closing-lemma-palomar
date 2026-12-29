module

public import ClosingVerification.FiberInterior
public import ClosingVerification.LinkDiagram

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Read the bottom level of a matching tree on the Q side of the
actual mark. The free variables are y,l on the left and z,W on the right. -/
noncomputable section
namespace Closing.Fold
open Local Angular LinkRound Set

abbrev Left := ℝ × Y
abbrev Right := Clock × Y
abbrev Ends := Triple Left Right
abbrev Cells := LinkRound.Data Left Right Right Left

def unitEnds : Set Ends := {x | |x.1| ≤ 2 ∧ ‖x.2.1‖ ≤ 1 ∧ ‖x.2.2‖ ≤ 1}

def readMark (r : Rates) (ρ t : ℝ) (x : Ends) : Model :=
  ((t*x.2.1.1,r.σ • (t • x.2.2.1)+e,ρ*x.1,r.lam • (t • x.2.2.2)),t • x.2.1.2)

theorem readMark_cont (r : Rates) (ρ t : ℝ) : Continuous (readMark r ρ t) := by
  unfold readMark
  fun_prop

theorem readMark_step (s : Formulas) (t : ℝ) (x : Ends) :
    s.step 0 (readMark s.rates s.r t x) =
      ((1+s.rates.σ*(t*x.2.1.1), t • x.2.2.1,
         s.r*(1-s.ξ)-(1+s.ζ)*(s.r*x.1), t • x.2.2.2),s.rates.lam • (t • x.2.1.2)) := by
  change s.rates.mark s.r s.ξ s.ζ _ = _
  simp [Rates.mark,readMark,inv_smul_smul₀ s.rates.hσ.ne',inv_smul_smul₀ s.rates.hl.ne']

variable {Δ b s σ l R δ t : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Family d b R s σ l δ K)
theorem Family.read_marker (ht : 0 ≤ t) (hu : t ≤ s^4) {x : Ends} (h : x ∈ unitEnds) :
    readMark a.r (s^4) t x ∈ Escape.marker a.r.σ R := by
  obtain ⟨hx,hy,hz⟩ := h
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hy
  rw [Prod.norm_def,max_le_iff] at hz
  have hb : t ≤ 1 := by linarith [a.scale.shift]
  have hv : s^4*|x.1| ≤ 2*s^4 := by nlinarith [show 0 ≤ s^4 by positivity]
  have hw : a.r.lam*(t*‖x.2.2.2‖) ≤ t :=
    (mul_le_of_le_one_left (mul_nonneg ht (norm_nonneg _)) (by linarith [a.fast.lam])).trans
      (mul_le_of_le_one_right ht hz.2)
  have hc := mul_le_of_le_one_right ht hz.1
  have hd := mul_le_of_le_one_right ht hy.2
  simp only [Escape.marker,mem_ofPred_eq,readMark,add_sub_cancel_right,Prod.norm_def,max_le_iff,
    norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht,abs_of_pos a.r.hσ,abs_of_pos a.r.hl,
    abs_of_nonneg (show 0 ≤ s^4 by positivity)]
  exact ⟨(mul_le_of_le_one_right ht hy.1).trans hb,mul_le_of_le_one_right a.r.hσ.le (hc.trans hb),
    ⟨by linarith [a.radius,a.scale.shift],by linarith [a.radius,a.scale.shift]⟩,
    by linarith [a.radius,a.scale.shift]⟩
#print axioms readMark_step
#print axioms Family.read_marker
end Closing.Fold
