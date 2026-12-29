module

public import ClosingVerification.Tuning
public import ClosingVerification.DigitsReal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Section 6.1. Passing from an affine comparison on all four pieces
to bounds on the two tuning parameters and on the new affine remainder.
The error allowance ϱ / 4 accommodates an O(r³) error for small r.
The spatial functions are scalar displacements F⁰ - id. -/
noncomputable section
namespace Closing.Tuning
open DigitsReal

def center (r : ℝ) (i : Fin 4) := (1-r) * digit i
def intervals (r : ℝ) : Set ℝ :=
  {x | ∃ i : Fin 4, ∃ w : ℝ, |w| ≤ 21/10 ∧ x = center r i + r * width i * w}

def Sstar : ℝ := ∑ i : Fin 4, (width i)⁻¹

theorem Sstar_eq : Sstar = 2+2*des.lam := by
  norm_num [Sstar,Fin.sum_univ_succ,width]
  <;> ring

abbrev Scalar := ℝ → ℝ
def jet (D : Scalar) : Point := (D 0, deriv D 0)
def affine (r : ℝ) (D : Scalar) : Point :=
  (∑ i : Fin 4, D (center r i) / (r * width i), ∑ i : Fin 4, deriv D (center r i))

def Tangent (r ϱ : ℝ) (D : Scalar) : Prop :=
  ∀ x ∈ intervals r, |D x - D 0 - deriv D 0 * x| ≤ ϱ ∧ |deriv D x - deriv D 0| ≤ ϱ

def Comparison (r ϱ : ℝ) (D E : Scalar) : Prop :=
  ∀ x ∈ intervals r, |E x - (affine r D).1 - (affine r D).2 * x| ≤ ϱ/4 ∧
    |deriv E x - (affine r D).2| ≤ ϱ/4

variable {r ϱ : ℝ} {D E : Scalar}

theorem center_mem (r : ℝ) (i : Fin 4) : center r i ∈ intervals r :=
  ⟨i,0,by norm_num,by ring⟩

theorem zero_mem (r : ℝ) : 0 ∈ intervals r := by
  simpa [center,digit] using center_mem r 0

theorem center_abs (hr : 0 < r) (hr' : r ≤ 1/10) (i : Fin 4) :
    |center r i| ≤ 1 := by
  rw [abs_le]
  unfold center
  constructor <;> nlinarith [digit_nonneg i,digit_le i]

theorem intervals_abs (hr : 0 < r) (hr' : r ≤ 1/10) {x : ℝ} (hx : x ∈ intervals r) :
    |x| ≤ 2 := by
  obtain ⟨i,w,hw,rfl⟩ := hx
  have hℓ : |width i| ≤ 2 := width_abs i
  have hd : |r * width i * w| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_of_pos hr]
    calc
      _ ≤ (1/10:ℝ)*2*(21/10) := mul_le_mul (mul_le_mul hr' hℓ (abs_nonneg _) (by norm_num))
        hw (abs_nonneg _) (by norm_num)
      _ ≤ 1 := by norm_num
  exact (abs_add_le _ _).trans ((add_le_add (center_abs hr hr' i) hd).trans_eq (by norm_num))

private theorem tangent_step (hr : 0 < r) (hr' : r ≤ 1/10) (hϱ : 0 < ϱ)
    (hc : Comparison r ϱ D E) : Tangent r ϱ E := by
  intro x hx
  obtain ⟨h₀,d₀⟩ := hc _ (zero_mem r)
  obtain ⟨h₁,d₁⟩ := hc x hx
  have hd : |(deriv E 0 - (affine r D).2) * x| ≤ ϱ/4*2 := by
    rw [abs_mul]
    exact mul_le_mul d₀ (intervals_abs hr hr' hx) (abs_nonneg _) (by positivity)
  simp only [abs_le,mul_zero,sub_zero] at h₀ h₁ d₀ d₁ hd ⊢
  constructor
  · constructor <;> linarith
  · constructor <;> linarith

private theorem center_bound (hr : 0 < r) (hr' : r ≤ 1/10)
    (hb : jet D ∈ box (1000*ϱ) (100*ϱ)) (ht : Tangent r ϱ D) (i : Fin 4) :
    |D (center r i) - D 0| ≤ 101*ϱ := by
  have hs : |deriv D 0| ≤ 100*ϱ := abs_le.mpr ⟨hb.1.2,hb.2.2⟩
  have he := (ht _ (center_mem r i)).1
  have hm : |deriv D 0 * center r i| ≤ 100*ϱ*1 := by
    rw [abs_mul]
    exact mul_le_mul hs (center_abs hr hr' i) (abs_nonneg _) ((abs_nonneg _).trans hs)
  rw [abs_le] at he hm ⊢
  constructor <;> linarith

private theorem constant_estimate (hr : 0 < r) (hr' : r ≤ 1/10)
    (hb : jet D ∈ box (1000*ϱ) (100*ϱ)) (ht : Tangent r ϱ D) :
    |(affine r D).1 - Sstar/r * D 0| ≤ 101*Sstar*ϱ/r := by
  let a (i : Fin 4) := (D (center r i) - D 0) / (r * width i)
  have hs : (affine r D).1 - Sstar/r * D 0 = ∑ i : Fin 4, a i := by
    unfold affine Sstar
    dsimp only
    rw [div_eq_mul_inv _ r,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold a
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [hs]
  calc
    _ ≤ ∑ i : Fin 4, |a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4, 101*ϱ/r * (width i)⁻¹ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hw : 0 < width i := width_pos i
      unfold a
      rw [abs_div, abs_of_pos (mul_pos hr hw)]
      exact (div_le_div_of_nonneg_right (center_bound hr hr' hb ht i)
        (mul_pos hr hw).le).trans_eq (by rw [div_mul_eq_div_div,div_eq_mul_inv _ (width i)])
    _ = _ := by rw [← Finset.mul_sum]; unfold Sstar; ring

private theorem slope_estimate (ht : Tangent r ϱ D) :
    |(affine r D).2 - 4 * deriv D 0| ≤ 4*ϱ := by
  have h : |∑ i : Fin 4, (deriv D (center r i) - deriv D 0)| ≤ ∑ _i : Fin 4, ϱ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (ht _ (center_mem r i)).2)
  simpa [Finset.sum_sub_distrib,affine] using h

theorem parameter_step (hr : 0 < r) (hr' : r ≤ 1/10) (hϱ : 0 < ϱ)
    (hb : jet D ∈ box (1000*ϱ) (100*ϱ)) (ht : Tangent r ϱ D) (hc : Comparison r ϱ D E) :
    Tangent r ϱ E ∧
    |(jet E).1 - Sstar/r * (jet D).1| ≤ 200*Sstar*ϱ/r ∧
    |(jet E).2 - 4 * (jet D).2| ≤ 5*4*ϱ := by
  refine ⟨tangent_step hr hr' hϱ hc, ?_, ?_⟩
  · have h := (hc _ (zero_mem r)).1
    rw [mul_zero,sub_zero] at h
    have hs := abs_sub_le (E 0) (affine r D).1 (Sstar/r * D 0)
    apply (hs.trans (add_le_add h (constant_estimate hr hr' hb ht))).trans
    rw [Sstar_eq]
    field_simp
    nlinarith [mul_nonneg lam_pos.le hϱ.le]
  · have h := (hc _ (zero_mem r)).2
    have hs := abs_sub_le (deriv E 0) (affine r D).2 (4 * deriv D 0)
    exact (hs.trans (add_le_add h (slope_estimate ht))).trans (by linarith)

#print axioms parameter_step
end Closing.Tuning

