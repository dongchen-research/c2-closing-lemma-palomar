module

public import OvalUniform

@[expose] public section
/-! Dependence on the four digit parameters and on g and τ. -/
noncomputable section
namespace Closing.ExplicitOval
open Filter Topology
open Analytic.Digits (scale center)

abbrev Params := DigitsReal.V × ℝ × ℝ
def base : Params := (Design.nominal,17/16,0)
def args (i : Oval.Label) (p : Params) : Coeff.Args :=
  ((coeff (p.1 3) (scale p.1) p.2.1 i.1).toVec,center p.1 i.2,p.2.2)

theorem center_cont (e : Fin 4) : Continuous (fun p : Params => center p.1 e) := by
  fin_cases e <;> simp [center] <;> fun_prop

theorem args_base (i : Oval.Label) :
    args i base = ((coeff (101/102) 1 (17/16) i.1).toVec,center Design.nominal i.2,0) := by
  have he : scale Design.nominal = 1 := by norm_num [scale,center,Design.nominal]
  simp only [args,base,he]
  rfl

set_option maxHeartbeats 600000 in
theorem args_cont (i : Oval.Label) : ContinuousAt (args i) base := by
  have hL : ContinuousAt (fun p : Params => scale p.1) base :=
    ((center_cont 3).sub (center_cont 0)).continuousAt
  have hc : ContinuousAt (fun p : Params => center p.1 i.2) base :=
    (center_cont i.2).continuousAt
  have hr₁ : ContinuousAt (fun p : Params => r₁ (p.1 3) i.1) base := by
    generalize i.1 = d
    fin_cases d <;> simp [r₁] <;> fun_prop (disch := norm_num [base,Design.nominal])
  have hr₂ : ContinuousAt (fun p : Params => r₂ (p.1 3) i.1) base := by
    generalize i.1 = d
    fin_cases d <;> simp [r₂] <;> fun_prop (disch := norm_num [base,Design.nominal])
  have hπ : ContinuousAt (fun p : Params => πD p.2.1 i.1) base := by
    generalize i.1 = d
    fin_cases d <;> simp [πD] <;> fun_prop (disch := norm_num [base])
  have hv₁ : ContinuousAt (fun p : Params => v₁ (p.1 3)) base := by
    unfold v₁
    fun_prop (disch := norm_num [base,Design.nominal])
  have hv₂ : ContinuousAt (fun p : Params => v₂ (p.1 3)) base := by
    unfold v₂
    fun_prop (disch := norm_num [base,Design.nominal])
  have hμ₁ : ContinuousAt (fun p : Params => μ₁ (p.1 3) (scale p.1) i.1) base := by
    unfold μ₁; fun_prop
  have hμ : ContinuousAt (fun p : Params => μ (p.1 3) (scale p.1) p.2.1 i.1) base := by
    unfold μ μ₂; fun_prop
  have hν₁ : ContinuousAt (fun p : Params => ν₁ (p.1 3) (scale p.1)) base := by
    unfold ν₁; fun_prop
  have hν : ContinuousAt (fun p : Params => ν (p.1 3) (scale p.1) p.2.1) base := by
    unfold ν ν₂; fun_prop
  have hd₁ : ContinuousAt (fun p : Params => δ₁ (p.1 3) (scale p.1) i.1) base := by
    unfold δ₁; fun_prop
  have hd : ContinuousAt (fun p : Params => D (p.1 3) (scale p.1) p.2.1 i.1) base := by
    unfold D δ₂; fun_prop
  unfold args
  dsimp only [coeff,Coeff.toVec,α,σ,η,χ]
  fun_prop

theorem good_near (Δ : ℝ) (hΔ : 0 < Δ) :
    ∀ᶠ p : Params in 𝓝 base, 0 < p.2.1 ∧
      ∀ i : Oval.Label, 0 < p.2.2 →
        (coeff (p.1 3) (scale p.1) p.2.1 i.1).good (center p.1 i.2) p.2.2 Δ := by
  apply Filter.Eventually.and
  · exact Coeff.evpos (f := fun p : Params => p.2.1) (by fun_prop) (by norm_num [base])
  rw [Filter.eventually_all]
  intro i
  have hc : center Design.nominal i.2 ≠ 0 := by
    generalize i.2 = e
    fin_cases e <;> norm_num [center,Design.nominal]
  have ht := (args_cont i).tendsto
  rw [args_base] at ht
  exact ht.eventually (Coeff.good_eventually _ _ Δ (nominal i.1) hc hΔ)

#print axioms good_near
end Closing.ExplicitOval
