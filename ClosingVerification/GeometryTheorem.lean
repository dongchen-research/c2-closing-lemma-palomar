module

public import ClosingVerification.Twelve
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Closing
open Concrete Infinity Homogeneous Oval
open DigitsReal (digit)
variable [des : Design] [fig : OvalData]

namespace Geometry

def param (τ ρ : ℝ) (z : Z) (i : Label) (y : Plane) : Concrete.U :=
  WithLp.toLp 2 (point τ ρ (z 0) (z 1) i y)

def readings (i : Label) (_y : Plane) (w : Concrete.U) : Prop :=
  digit 1*w 0 + digit 2*w 1 = digit i.1.castSucc ∧
  digit 1+(digit 2-digit 1)*w 0+(1-digit 1)*w 1 = digit i.1.succ

theorem readings_param (τ ρ : ℝ) (z : Z) (i : Label) (y : Plane) :
    readings i y (param τ ρ z i y) := by
  have obs := fig.observations τ ρ (z 0) (z 1) i y
  have hx : param τ ρ z i y 0 = (if i.1 = 1 then 1 else 0) := obs.1
  have hy : param τ ρ z i y 1 = (if i.1 = 2 then 1 else 0) := obs.2.1
  unfold readings
  rw [hx,hy]
  rcases i with ⟨d,e⟩
  fin_cases d
  · change digit 1 * 0 + digit 2 * 0 = 0 ∧
      digit 1 + (digit 2 - digit 1) * 0 + (1 - digit 1) * 0 = digit 1
    constructor <;> ring
  · change digit 1 * 1 + digit 2 * 0 = digit 1 ∧
      digit 1 + (digit 2 - digit 1) * 1 + (1 - digit 1) * 0 = digit 2
    constructor <;> ring
  · change digit 1 * 0 + digit 2 * 1 = digit 2 ∧
      digit 1 + (digit 2 - digit 1) * 0 + (1 - digit 1) * 1 = 1
    constructor <;> ring

#print axioms readings_param
end Geometry

open Geometry

structure Geometric (Δ τ ρ : ℝ) (F : Concrete.V → Out) : Prop where
  homogeneous : ∀ r : ℝ, ∀ s, F (r • s) = r^2 • F s
  bounds : ∃ C : ℝ, 0 < C ∧ ∀ s, F s = 0 → Bound C s ∧ (s ≠ 0 → Strict C s)
  ovals : ∀ i : Label, Properties Δ τ i
  values : ∀ z : Z, ∀ i : Label, ∀ y : Plane, readings i y (param τ ρ z i y)
  exact_fiber : ∀ z : Z, ‖z‖ = 1 → ∀ w : Concrete.U, F (1,z,w) = 0 ↔
    ∃ i : Label, ∃ y ∈ component τ i, w = param τ ρ z i y
  rank : ∀ z : Z, ‖z‖ = 1 → ∀ w : Concrete.U, F (1,z,w) = 0 →
    Function.Surjective (fderiv ℝ (fun W => F (1,z,W)) w)

end Closing
