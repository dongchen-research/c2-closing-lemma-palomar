module

public import ExplicitOval
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
The fourth-order contact of the reduced real curves in Proposition 2.2.
The implicit function is constructed here. No existence or regularity assumption
on a branch is made. The statement is local at the specified contact.
-/
open Filter Topology Asymptotics
open scoped ContDiff
noncomputable section
namespace Closing.ExplicitOval
open Quadrics

/-- At a simple vertical root, a factorization y j(x,y) = a x⁴ gives
a smooth local graph with the exact leading coefficient a / j(0,0). -/
theorem graph (a : ℝ) (j : ℝ × ℝ → ℝ)
    (hj : ContDiff ℝ ∞ j) (hn : j (0,0) ≠ 0) :
    ∃ h : ℝ → ℝ, h 0 = 0 ∧ ContDiffAt ℝ ∞ h 0 ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), p.2 * j p = a * p.1 ^ 4 ↔ h p.1 = p.2) ∧
      (fun t => h t - a / j (0,0) * t^4) =O[𝓝 0] (fun t => t^5) := by
  let f (p : ℝ × ℝ) := p.2 * j p - a * p.1 ^ 4
  have hf : ContDiffAt ℝ ∞ f (0,0) := by
    unfold f
    fun_prop
  have hnz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h0 : f (0,0) = 0 := by simp [f]
  have hdj : DifferentiableAt ℝ (fun y : ℝ => j (0,y)) 0 :=
    (hj.differentiable hnz).differentiableAt.comp 0 (hasFDerivAt_prodMk_right _ _).differentiableAt
  have hd : HasDerivAt (fun y : ℝ => f (0,y)) (j (0,0)) 0 := by
    simpa [f, Pi.mul_def] using! (hasDerivAt_id' (0 : ℝ)).mul hdj.hasDerivAt
  have hinv : (fderiv ℝ f (0,0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    have ht := (hf.differentiableAt hnz).hasFDerivAt.comp (0 : ℝ)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) 0)
    exact ⟨_, (hd.hasFDerivAt_equiv hn).unique ht⟩
  let h := hf.implicitFunction hnz hinv
  have hh : h 0 = 0 := hf.implicitFunction_apply_self hnz hinv
  have hs : ContDiffAt ℝ ∞ h 0 := hf.contDiffAt_implicitFunction hnz hinv
  refine ⟨h, hh, hs, ?_, ?_⟩
  · have he : ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), f p = f (0,0) ↔ h p.1 = p.2 :=
      hf.eventually_apply_eq_iff_implicitFunction hnz hinv
    simpa only [h0, f, sub_eq_zero] using he
  · have he : ∀ᶠ t in 𝓝 (0 : ℝ), f (t,h t) = f (0,0) :=
      hf.eventually_apply_implicitFunction hnz hinv
    let u (t : ℝ) := j (t, h t)
    have hu : DifferentiableAt ℝ u 0 :=
      (hj.differentiable hnz).differentiableAt.comp 0
        (differentiableAt_id.prodMk (hs.differentiableAt hnz))
    have hu0 : u 0 = j (0,0) := by simp [u, hh]
    have hne : u 0 ≠ 0 := hu0.symm ▸ hn
    have hu' : DifferentiableAt ℝ (fun t => a / u t) 0 :=
      (differentiableAt_const a).div hu hne
    have hO := hu'.isBigO_sub.mul (isBigO_refl (fun t : ℝ => t^4) (𝓝 0))
    apply hO.congr'
    · filter_upwards [he, hu.continuousAt.eventually_ne hne] with t hft hnt
      have ht : h t * u t = a * t ^ 4 := by
        rw [h0] at hft
        exact sub_eq_zero.mp hft
      change (a / u t - a / u 0) * t ^ 4 = _
      rw [hu0, sub_mul, div_mul_eq_mul_div, ← ht, mul_div_cancel_right₀ _ hnt]
    · exact Eventually.of_forall (fun t => by change (t - 0) * t ^ 4 = t ^ 5; ring)

#print axioms graph
end Closing.ExplicitOval
