module

public import ClosingVerification.DigitsReal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! Section 8. Write θ = r^(1/4). Each constant is independent of the
depth. The projections use the normalized kappa of Lemma 2.1. -/
namespace Closing.CarryImprovement
variable [des : Design]
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open DigitsReal
noncomputable section
abbrev Three := Fin 3 → ℝ

def offset (d : V) (b shift : Three) : Three :=
  ![d 0 - shift 0, d 0 + d 1 + b 0 - shift 1,
    d 0 + d 1 + d 2 + b 0 + b 1 - shift 2]

def total (d : V) (b : Three) : ℝ := (∑ j, d j) + (∑ i, b i)

def extend (θ : ℝ) (d : V) (b shift : Three) : V :=
  ![offset d b shift 0 / θ, offset d b shift 1 / θ, offset d b shift 2 / θ, total d b / θ]

theorem translations {θ U V : ℝ} {d : Fin 4 → ℝ} {b shift : Three} (hθ : 0 < θ)
    (hb : ∀ i : Fin 3, b i = θ * (V / width i.succ - U / width i.castSucc))
    (hs : ∀ i : Fin 3, shift i = θ * U / width i.castSucc) (i : Fin 4) :
    width i * d i = θ * ((U - V) + (if i = 0 then V else 0) - (if i = 3 then U else 0)
      + width i * (extend θ d b shift i - (if i = 0 then 0 else extend θ d b shift (i-1)))) := by
  have hn := lam_pos.ne'
  fin_cases i <;>
    norm_num [extend,offset,total,Fin.sum_univ_four,Fin.sum_univ_three,hb,hs,width] <;>
    field_simp <;> ring

/-- P is the product of the remaining link derivatives. The final
factor is exactly one. -/
def intercept (d : V) (b P : Three) :=
  d 3 + ∑ i : Fin 3, P i * (d i.castSucc + b i)

/-- The weighted observation equations and fourth-order estimates.
Y i e denotes the weighted height p*ᵢ Hᵢₑ and G i = p*ᵢ γᵢ / τ.
The smallness assumption on the offsets is only a fixed threshold,
independent of θ. It is not a bound by a multiple of θ. -/
structure Rounds (C θ : ℝ) (d : V) (b shift : Three) : Prop where
  one : 1 ≤ C
  pos : 0 < θ
  tiny : 100*C^2*θ ≤ 1
  hb : ∀ i, |b i| ≤ C * θ
  hs : ∀ i, |shift i| ≤ C * θ
  local_bound : ∀ i, 100*C^2*|offset d b shift i| ≤ 1
  observations : ∃ (P G : Three) (Y : Fin 3 → V) (a : ℝ),
    (∀ i, |P i - 1| ≤ C * θ^3) ∧
    (∀ i, 1 ≤ C * G i) ∧
    (∀ e, |intercept d b P + a * digit e + ∑ i, Y i e| ≤ C * θ^4) ∧
    (∀ i e, |Y i e - (G i * (offset d b shift i)^4) * kappa e| ≤
      C * (θ^4 + |offset d b shift i|^5 + θ^2 * |offset d b shift i|^3))

variable {C θ : ℝ} {d : V} {b shift : Three}

theorem scale_small (hC : 1 ≤ C) {x : ℝ} (hx : 0 ≤ x) (h : 100*C^2*x ≤ 1) :
    x ≤ 1 := by
  have hc : 1 ≤ C^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hc hx]

theorem absorb {x g : ℝ} (hC : 1 ≤ C) (hθ : 0 < θ)
    (ht : 100*C^2*θ ≤ 1) (hx : 100*C^2*|x| ≤ 1) (hg : 1 ≤ C*g) :
    C * (θ^4 + |x|^5 + θ^2 * |x|^3) ≤ g * x^4 / 40 + 2*C * θ^4 := by
  have hc : 0 < C := by linarith
  have hy : (|x|)^4 = x^4 := by rw [Even.pow_abs (by decide : Even 4)]
  have h' (t : ℝ) (ht' : 100*C^2*t ≤ 1) : C*t ≤ g/100 := by
    apply le_of_mul_le_mul_left _ hc
    nlinarith
  have ha : C * |x|^5 ≤ g*x^4 / 100 := by
    have m := mul_le_mul_of_nonneg_right (h' _ hx) (pow_nonneg (abs_nonneg x) 4)
    rw [hy] at m
    rw [pow_succ,hy]
    linarith
  have hb : C*θ^2*|x|^3 ≤ C*θ^4 + g*x^4/100 := by
    rcases le_total |x| θ with he | he
    · have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) he 3)
        (show 0 ≤ C*θ^2 by positivity)
      have hθ' := scale_small hC hθ.le ht
      have hg' : 0 ≤ g := by
        by_contra! hn
        nlinarith
      linarith [mul_le_mul_of_nonneg_left hθ' (show 0 ≤ C*θ^4 by positivity),
        show 0 ≤ g*x^4 by positivity]
    · have m := mul_le_mul_of_nonneg_left he (show 0 ≤ C*θ*|x|^3 by positivity)
      have n := mul_le_mul_of_nonneg_right (h' _ ht) (pow_nonneg (abs_nonneg x) 4)
      rw [← hy] at *
      linarith [show 0 ≤ C*θ^4 by positivity]
  have hg' : 0 ≤ g := by
    by_contra! hn
    nlinarith
  linarith [show 0 ≤ g*x^4 by positivity]

#print axioms translations
end
end Closing.CarryImprovement

