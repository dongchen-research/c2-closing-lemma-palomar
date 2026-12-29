module

public import ClosingVerification.Quadrics
public import Mathlib.Analysis.Asymptotics.Ring

@[expose] public section
noncomputable section
namespace Closing
open DigitsReal Filter Topology Asymptotics Quadrics
open scoped ContDiff
namespace Oval
abbrev Plane := ℝ × ℝ
abbrev Label := Fin 3 × Fin 4
def kind (i : Fin 3) := i
end Oval
open Oval
abbrev Lifted := Fin 13 → ℝ

class OvalData [des : Design] where
  point : ℝ → ℝ → ℝ → ℝ → Label → Plane → Lifted
  curve : ℝ → Label → Set Plane
  gamma : Fin 3 → ℝ
  regular : ∀ τ ρ i, ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × Plane =>
    point τ ρ (p.1 0) (p.1 1) i p.2)
  observations : ∀ τ ρ u v i y,
    let w := point τ ρ u v i y
    let E := digit i.2 + y.1
    w 0 = (if i.1 = 1 then 1 else 0) ∧
    w 1 = (if i.1 = 2 then 1 else 0) ∧
    M₁ (w 4) (w 5) + mid * width i.1.castSucc = width i.1.castSucc * E ∧
    M₂ (w 4) (w 5) + mid * width i.1.succ = width i.1.succ * E + y.2

variable [des : Design] [fig : OvalData]
def Contact.gamma := fig.gamma
namespace Oval
def point := fig.point
def component := fig.curve
structure Properties (Δ τ : ℝ) (i : Label) : Prop where
  near : ∀ y ∈ component τ i, |y.1| + |y.2| < Δ
  sign : ∀ y ∈ component τ i, y = 0 ∨ 0 < centered i.2 * y.2
  only_zero : ∀ t, (t,0) ∈ component τ i ↔ t = 0
  bound : ∀ y ∈ component τ i, |y.1|^4 ≤ 4 * |y.2|
  contact : 0 < Contact.gamma (kind i.1) ∧
    ∃ h : ℝ → ℝ, h 0 = 0 ∧ ContDiffAt ℝ ∞ h 0 ∧
      (∀ᶠ y : Plane in 𝓝 (0,0), y ∈ component τ i ↔ h y.1 = y.2) ∧
      (fun t => h t - Contact.gamma (kind i.1) * (kappa i.2 / τ) * t^4) =O[𝓝 0] (fun t => t^5)
  factor : ∃ f : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry f) ∧
    f 0 0 ≠ 0 ∧ ∀ y ∈ component τ i, y.2 * f y.1 y.2 = y.1^4
end Oval
end Closing
