module

public import ClosingVerification.PassageCross

@[expose] public section
/-! The estimate at the mark end of Section 4. The stable and unstable
boundary boxes have separate scales γ and h. Write a = A⁻¹. -/
namespace Closing.Passage
open Finset Real
noncomputable section

variable {n : ℕ} {a γ h ε C R : ℝ}

theorem reflected_geometric (ha : 0 ≤ a) (hlt : a < 1) (n : ℕ) :
    ∑ j ∈ range n, a^(n-j) ≤ a/(1-a) := by
  have he : ∑ j ∈ range n, a^(n-j) = a * ∑ j ∈ range n, a^j := by
    rw [← sum_range_reflect (fun j => a^j) n,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [← pow_succ',show n-1-j+1=n-j by omega]
  rw [he]
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (geometric ha hlt n) ha

theorem box_sum (ha : 0 ≤ a) (hlt : a < 1) (γ h : ℝ) (n : ℕ) :
    ∑ j ∈ range n, a^j * (γ + h*a^(n-j))^2 ≤
      2 * (γ^2 + h^2 * a^n) / (1-a) := by
  have hs : ∀ j ∈ range n, a^j * (γ + h*a^(n-j))^2 ≤
      2*γ^2 * a^j + 2*h^2*a^n * a^(n-j) := by
    intro j hj
    have he : a^j * a^(n-j) = a^n := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt (mem_range.mp hj))]
    have hp : 0 ≤ a^j * (γ - h*a^(n-j))^2 := by positivity
    linarith [congrArg (fun z => 2*h^2*z*a^(n-j)) he]
  refine (sum_le_sum hs).trans ?_
  rw [sum_add_distrib, ← mul_sum,← mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (geometric ha hlt n) (show 0 ≤ 2*γ^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left (reflected_geometric ha hlt n)
    (show 0 ≤ 2*h^2*a^n by positivity)
  have h3 := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hlt.le (show 0 ≤ 1-a by linarith))
      (show 0 ≤ 2*h^2*a^n by positivity)
  simp only [div_eq_mul_inv] at *
  linarith

/-- u is the unstable second variation, s the stable second variation,
and x controls the relative factors in the inverse products.
C absorbs the first-variation and block estimates. -/
theorem mark_hessian {x s u : Seq} (ha : 0 < a) (hlt : a < 1) (he : 0 ≤ ε)
    (hc : 0 ≤ C) (hx : ∀ j < n, 0 ≤ x j) (hu : ∀ j ≤ n, 0 ≤ u j)
    (hs : ∀ j ≤ n, 0 ≤ s j) (hz : u n = 0)
    (hr : ∑ j ∈ range n, x j ≤ R) (hm : mass n s ≤ C * ε * h^2)
    (hstep : ∀ j < n, u j ≤ (a + ε*x j) * u (j+1) +
      C * ε * (a^(n-j) * s j + (γ + h*a^(n-j))^2)) :
    u 0 ≤ exp (ε*R/a) * (C*ε*(C*ε + 2/(1-a))*(γ^2 + h^2*a^n)) := by
  have hv := reverse_variation (f := fun j => C*ε*(a^(n-j)*s j + (γ + h*a^(n-j))^2))
    ha he hx hu (fun j hj => by have := hs j hj.le; positivity) hstep hr
  rw [hz,mul_zero,zero_add] at hv
  refine hv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hs' : ∑ j ∈ range n, s j ≤ C * ε * h^2 :=
    (sub_mass hs (by omega : n ≤ n+1)).trans hm
  have heq : (∑ j ∈ range n, a^j * (C*ε*(a^(n-j)*s j + (γ + h*a^(n-j))^2))) =
      C*ε * (a^n * (∑ j ∈ range n, s j) + ∑ j ∈ range n, a^j * (γ + h*a^(n-j))^2) := by
    rw [mul_sum (a := a^n), ← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have ho : a^j * a^(n-j) = a^n := by
      rw [← pow_add,Nat.add_sub_of_le (le_of_lt (mem_range.mp hj))]
    rw [← ho]
    ring
  rw [heq,mul_assoc (C*ε)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb := box_sum ha.le hlt γ h n
  rw [div_eq_mul_inv] at hb
  rw [div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_left hs' (show 0 ≤ a^n by positivity),
    show 0 ≤ C*ε*γ^2 by positivity]

#print axioms mark_hessian
end
end Closing.Passage

