module

public import Mathlib.Geometry.Manifold.Diffeomorph

@[expose] public section
/-! The longitudinal coordinate before folding the two strips. -/
noncomputable section
namespace Closing.Speed
open scoped Manifold ContDiff
open Set Filter Topology

def P : Set ℝ := Icc 0 3
def Q : Set ℝ := Icc 4 16
def strip (q : Bool) : Set ℝ := if q then Q else P

def zone (b σ : ℝ) : Fin 4 → Set ℝ :=
  ![Icc (1-2*σ) (1+10*σ), Icc (2-b) (2+2*b), Icc 6 9, Icc (14-10*σ) (14+2*σ)]

def row (b σ : ℝ) : Fin 4 → ℝ → ℝ :=
  ![fun x => -(14+(1-x)/σ)-9/4, fun x => -(2+(2-x)/b)-9/4,
    fun x => (x-6)+9/4, fun x => 14+(x-14)/σ+9/4]

def fold (f : ℝ → ℝ) (x : ℝ) : ℝ := |f x| - 9/4

structure Schedule (b σ : ℝ) (f : ℝ → ℝ) : Prop where
  mono : StrictMono f
  left : f (-3) = -18-9/4
  zero : f 0 = -17-9/4
  three : f 3 = -1
  four : f 4 = 1
  sixteen : f 16 = 17+9/4
  right : f 19 = 18+9/4
  exact_on : ∀ i, ∀ x ∈ zone b σ i, f =ᶠ[𝓝 x] row b σ i
  PQ : ∀ x ∈ P, fold f x ∈ Q → x ∈ zone b σ 0
  PP : ∀ x ∈ P, fold f x ∈ P → x ∈ zone b σ 1
  QP : ∀ x ∈ Q, fold f x ∈ P → x ∈ zone b σ 2
  QQ : ∀ x ∈ Q, fold f x ∈ Q → x ∈ zone b σ 3

def SchedulePath (b σ : ℝ) (F : ℝ → ℝ ≃ₘ[ℝ] ℝ) : Prop :=
  ContDiff ℝ ∞ (fun z : ℝ × ℝ => F z.1 z.2) ∧ (∀ x, F 0 x = x) ∧ Schedule b σ (F 1)
end Closing.Speed

