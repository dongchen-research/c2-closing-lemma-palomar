module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Work with the polar form B of the twelve quadrics, so G(A) = B(A,A) / 2
and its derivative at A applied to v is B(A,v). All coordinates are real.
-/
noncomputable section

namespace Closing.Angular

open Module
abbrev Clock := Fin 2 → ℝ
abbrev Direction := {z : Clock // z 0 ^ 2 + z 1 ^ 2 = 1}
abbrev U := Fin 13 → ℝ
abbrev V := ℝ × Clock × U
abbrev Y := Fin 12 → ℝ
abbrev ErrorMap := V →ₗ[ℝ] Y

def uAxis : U →ₗ[ℝ] V :=
  (LinearMap.inr ℝ ℝ (Clock × U)).comp (LinearMap.inr ℝ Clock U)

def hAxis : V := (1,0,0)

structure System where
  B : V →ₗ[ℝ] V →ₗ[ℝ] Y
  contact : Fin 3 → Fin 4 → Direction → U
  L : Fin 3 → Fin 4 → Direction → Y →ₗ[ℝ] ℝ
  target : Fin 3 → U →ₗ[ℝ] ℝ
  w : Fin 4 → ℝ

namespace System
variable (D : System)

def A (d : Fin 3) (e : Fin 4) (z : Direction) : V :=
  (1,z.val,D.contact d e z)

def G (p : V) : Y := (2 : ℝ)⁻¹ • D.B p p

theorem G_zero_iff (p : V) : D.G p = 0 ↔ D.B p p = 0 := by
  simp [G]

/-- Only the special case of the bounds in (1) on the zero-clock slice is needed. -/
def NoAxis : Prop :=
  ∀ (h : ℝ) (u : U), D.G (h,0,u) = 0 → h = 0 ∧ u = 0

theorem noAxis_of_bounds (C : ℝ)
    (h : ∀ (t : ℝ) (z : Clock) (u : U), D.G (t,z,u) = 0 →
      (∀ i, |u i| ≤ C * |t|) ∧ |z 0 ^ 2 + z 1 ^ 2 - t ^ 2| ≤ t ^ 2 / 10) :
    D.NoAxis := by
  intro t u hg
  obtain ⟨hu,hz⟩ := h t 0 u hg
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg t)] at hz
  have ht : t = 0 := by nlinarith [sq_nonneg t]
  refine ⟨ht, ?_⟩
  funext i
  simpa [ht] using hu i

/-- The contact equations, the row solve and the constant value on each type. -/
structure Contacts : Prop where
  sum_w : ∑ e, D.w e = 0
  vanish : ∀ d e z, D.G (D.A d e z) = 0
  row : ∀ d e z c, D.L d e z (D.B (D.A d e z) (uAxis c)) = D.target d c
  value : ∀ d e z, D.target d (D.contact d e z) = D.target d (D.contact d 0 z)

def response : (V → Y) →ₗ[ℝ] (Direction → ℝ) where
  toFun F z := ∑ e, D.w e * ∑ d, D.L d e z (F (D.A d e z))
  map_add' := by
    intro F H
    funext z
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, mul_add]
  map_smul' := by
    intro c F
    funext z
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro d _
    ring

def translate : U →ₗ[ℝ] ErrorMap := D.B.flip.comp uAxis

theorem translate_injective (ha : D.NoAxis) : Function.Injective D.translate := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  have h : D.B (uAxis c) (uAxis c) = 0 := congrArg (fun f : ErrorMap => f (uAxis c)) hc
  exact (ha 0 c ((D.G_zero_iff _).2 h)).2

theorem translate_zero (hc : D.Contacts) (c : U) :
    D.response (D.translate c) = 0 := by
  funext z
  change (∑ e, D.w e * ∑ d, D.L d e z (D.B (D.A d e z) (uAxis c))) = 0
  simp_rw [hc.row]
  rw [← Finset.sum_mul, hc.sum_w, zero_mul]

theorem input_dimension : finrank ℝ (ErrorMap × ℝ) = 193 := by
  simp [ErrorMap, V, Clock, U, Y, finrank_prod, finrank_linearMap]

/-- A constant error is represented at contacts by the linear map p ↦ p.h • μ. -/
def height (μ : Y) : ErrorMap := (LinearMap.fst ℝ ℝ (Clock × U)).smulRight μ

def radial (p : V) : Y := D.B p (0,p.2.1,0)

/-- Euler's identity cancels the radial and height derivatives after weighting. -/
theorem radial_balance (hc : D.Contacts) (z : Direction) :
    D.response D.radial z + D.response (D.B.flip hAxis) z = 0 := by
  have hterm (d : Fin 3) (e : Fin 4) :
      D.L d e z (D.radial (D.A d e z) + D.B.flip hAxis (D.A d e z)) =
      - D.target d (D.contact d 0 z) := by
    let a := D.A d e z
    have decomp : (0,a.2.1,0) + hAxis + uAxis (D.contact d e z) = a := by
      ext <;> simp [a, A, hAxis, uAxis]
    have hzero : D.B a a = 0 := (D.G_zero_iff a).mp (hc.vanish d e z)
    have sum : D.radial a + D.B.flip hAxis a = -D.B a (uAxis (D.contact d e z)) := by
      apply eq_neg_of_add_eq_zero_left
      change D.B a (0,a.2.1,0) + D.B a hAxis + D.B a (uAxis (D.contact d e z)) = 0
      rw [← map_add, ← map_add, decomp, hzero]
    rw [sum, map_neg, hc.row, hc.value]
  change (D.response D.radial + D.response (D.B.flip hAxis)) z = 0
  rw [← map_add]
  change (∑ e, D.w e * ∑ d, D.L d e z (D.radial (D.A d e z) +
    D.B.flip hAxis (D.A d e z))) = 0
  simp_rw [hterm]
  rw [← Finset.sum_mul, hc.sum_w, zero_mul]

/-- Surjectivity of the contact derivative, equivalently rank twelve, gives
uniqueness of each row in the prescribed solve. -/
theorem row_unique (hc : D.Contacts) (d : Fin 3) (e : Fin 4) (z : Direction)
    (hr : Function.Surjective ((D.B (D.A d e z)).comp uAxis))
    (l : Y →ₗ[ℝ] ℝ) (hl : ∀ c, l (D.B (D.A d e z) (uAxis c)) = D.target d c) :
    l = D.L d e z := by
  apply LinearMap.ext
  intro y
  obtain ⟨c, rfl⟩ := hr y
  exact (hl c).trans (hc.row d e z c).symm

end System
end Closing.Angular
