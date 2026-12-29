module

public import ClosingVerification.ClosingCore
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Lemma 2.1. The span and the quotient are real vector spaces. -/
namespace Closing.AnchorDigits
open Module
noncomputable section

abbrev V := Fin 4 → ℝ
def digit : V := ![0, 1/8, 1/2, 1]
def width : V := ![1, 102/101, 102/101, 1]
def centered (i : Fin 4) : ℝ := digit i - 13/32
def kappa (i : Fin 4) : ℝ := (centered i * (1 + centered i ^ 2) ^ 2)⁻¹
def columns : Fin 3 → V := ![fun _ => 1, digit, kappa]
def N₀ := Submodule.span ℝ (Set.range columns)

theorem independent : LinearIndependent ℝ columns := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  rw [Fin.sum_univ_three] at h
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h2 h3
  norm_num [columns, digit, kappa, centered] at h0 h2 h3
  fin_cases i <;> simp <;> linarith

theorem dimension : finrank ℝ N₀ = 3 := by
  unfold N₀
  rw [finrank_span_eq_card independent, Fintype.card_fin]

theorem codimension : finrank ℝ (V ⧸ N₀) = 1 := by
  have h := N₀.finrank_quotient_add_finrank
  rw [dimension, finrank_pi, Fintype.card_fin] at h
  omega

def row : V →ₗ[ℝ] ℝ where
  toFun x := (Digits.w0 : ℝ)*x 0 + (Digits.w1 : ℝ)*x 1 +
    (Digits.w2 : ℝ)*x 2 + (Digits.w3 : ℝ)*x 3
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' a x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem row_zero {v : V} (h : v ∈ N₀) : row v = 0 := by
  suffices hk : N₀ ≤ LinearMap.ker row from hk h
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  change row (columns j) = 0
  fin_cases j <;>
    norm_num [row, columns, digit, centered, kappa, Digits.w0, Digits.w1,
      Digits.w2, Digits.w3, Digits.ratio]

theorem no_coordinate (i : Fin 4) : Pi.single i (1 : ℝ) ∉ N₀ := by
  intro hi
  have h := row_zero hi
  fin_cases i <;>
    norm_num [row, Pi.single_apply, Digits.w0, Digits.w1, Digits.w2, Digits.w3,
      Digits.ratio] at h

def index8 : Fin 4 → Fin 9 := ![0,1,4,8]
def qdigit (j : Fin 4) : ℚ := (((index8 j).val : ℤ) : ℚ)/8

theorem digit_cast (j : Fin 4) : (qdigit j : ℝ) = digit j := by
  fin_cases j <;> norm_num [qdigit, index8, digit]

theorem separation (i j : Fin 4 → Fin 4)
    (h : (fun e => width e * (digit (i e) - digit (j e))) ∈ N₀) :
    ∀ e, digit (i e) - digit (j e) = 0 := by
  let d (e : Fin 4) := qdigit (i e) - qdigit (j e)
  have hd (e : Fin 4) : Digits.GridDiff (d e) :=
    Digits.grid_difference (index8 (i e)) (index8 (j e))
  have castD (e : Fin 4) : (d e : ℝ) = digit (i e) - digit (j e) := by
    simp [d, digit_cast]
  have hz := row_zero h
  have hq : Digits.w0*d 0 + Digits.w1*(102/101)*d 1 +
      Digits.w2*(102/101)*d 2 + Digits.w3*d 3 = 0 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    simp only [castD]
    simpa [row, width, mul_assoc] using hz
  obtain ⟨h0, h1, h2, h3⟩ :=
    Digits.weighted_separation (hd 0) (hd 1) (hd 2) (hd 3) hq
  intro e
  rw [← castD]
  have he : d e = 0 := by fin_cases e <;> assumption
  rw [he, Rat.cast_zero]

theorem lemma_2_1 :
    finrank ℝ (V ⧸ N₀) = 1 ∧
    (∀ i : Fin 4, Pi.single i (1 : ℝ) ∉ N₀) ∧
    (∀ (D : V) (i j : Fin 4 → Fin 4), (∀ e, D e = digit (i e) - digit (j e)) →
      (fun e => width e * D e) ∈ N₀ → D = 0) := by
  refine ⟨codimension, no_coordinate, ?_⟩
  intro D i j hD h
  have he := separation i j (by simpa only [hD] using h)
  funext e
  exact (hD e).trans (he e)

#print axioms lemma_2_1
end
end Closing.AnchorDigits
