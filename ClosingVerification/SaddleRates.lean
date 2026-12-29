module

public import ClosingVerification.SaddleModel
public import ClosingVerification.GlobalTrapping

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! The strict spectral margins and the uniform strong tail tolerance
can be met before the choice of the period and the mark parameter. -/
noncomputable section
namespace Closing.Fold
open Filter Topology Set Local Local.Split
variable {Δ b R s δ : ℝ} {K : Set Concrete.V}

theorem saddle_rates (d : Switch.Data Δ) (hb : 0 < b) (hb' : b < 1/100)
    (hs : 0 < s) (R δ : ℝ) (K : Set Concrete.V) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ l ∈ Ioo 0 σ, ∀ a : Family d b R s σ l δ K,
      Separated a.r ∧ a.r.lam < σ ∧ σ ≤ 1 ∧ σ ≤ (b/2)^2 ∧ R*σ ≤ s^9/3*(b/2)^2 := by
  have ha : ∀ᶠ σ : ℝ in 𝓝 0, σ < 1 ∧ σ < (b/2)^2 ∧
      σ < ((b/s^4)⁻¹)^2 ∧ R*σ < s^9/3*(b/2)^2 := by
    apply IsOpen.mem_nhds (s := {σ : ℝ | σ < 1 ∧ σ < (b/2)^2 ∧
      σ < ((b/s^4)⁻¹)^2 ∧ R*σ < s^9/3*(b/2)^2})
    · simp only [ofPred_and]
      repeat' first | apply IsOpen.inter | apply isOpen_lt
      all_goals fun_prop
    · simp only [mem_setOf_eq,mul_zero]
      exact ⟨zero_lt_one,by positivity,by positivity,by positivity⟩
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds] with σ hσ l hl a
  refine ⟨⟨?_,?_,?_,?_,?_⟩,by rw [a.contraction]; exact hl.2,hσ.1.le,hσ.2.1.le,hσ.2.2.2.le⟩
  · rw [a.rate]; linarith
  · rw [a.expansion]
    apply (one_lt_div (by positivity : 0 < s^4)).2
    linarith [a.scale.exp,show 0 < s^4 by positivity]
  · rw [a.rate,a.contraction]
    exact hl.2.trans (hσ.2.1.trans_le (by nlinarith))
  · rw [a.expansion,a.transverse]; exact hσ.2.2.1
  · rw [a.contraction,a.transverse]; exact hl.2.le

#print axioms saddle_rates
end Closing.Fold
