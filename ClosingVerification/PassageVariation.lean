module

public import ClosingVerification.PassageSums

@[expose] public section
/-! Relative products and variation of constants without any loss in the
geometric rate. All error budgets are summed before exponentiation. -/
namespace Closing.Passage
open Finset Real
noncomputable section

variable {x v f : Seq} {n i : ℕ} {a R ε : ℝ}

def convolution (a v₀ : ℝ) (f : Seq) (i : ℕ) :=
  a^i * v₀ + ∑ j ∈ range i, a^(i-1-j) * f j

theorem convolution_succ (a v₀ : ℝ) (f : Seq) (i : ℕ) :
    convolution a v₀ f (i+1) = a * convolution a v₀ f i + f i := by
  have he : ∑ j ∈ range i, a^(i+1-1-j)*f j = a * ∑ j ∈ range i, a^(i-1-j)*f j := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show i+1-1-j = (i-1-j)+1 by omega,pow_succ]
    ring
  unfold convolution
  rw [sum_range_succ,he,pow_succ,Nat.add_sub_cancel,Nat.sub_self,pow_zero]
  ring

theorem exponential_step (ha : 0 < a) (u : ℝ) : a + u ≤ a * exp (u/a) := by
  have hm := mul_le_mul_of_nonneg_left (add_one_le_exp (u/a)) ha.le
  rw [mul_add,mul_div_cancel₀ _ ha.ne'] at hm
  linarith

theorem relative_product (ha : 0 < a) (he : 0 ≤ ε)
    (hx : ∀ j ≤ n, 0 ≤ x j) (hr : mass n x ≤ R) (hi : i ≤ n) :
    ∏ j ∈ range i, (a + ε*x j) ≤ a^i * exp (ε*R/a) := by
  calc
    _ ≤ ∏ j ∈ range i, a * exp (ε*x j/a) := by
      refine prod_le_prod₀ (fun j hj => ?_) (fun j _ => exponential_step ha _)
      have hp := hx j (le_trans (le_of_lt (mem_range.mp hj)) hi)
      positivity
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_const,card_range,← exp_sum]
      simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (exp_monotone (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((sub_mass hx (by omega : i ≤ n+1)).trans hr) he) (inv_nonneg.mpr ha.le)))
          (by positivity)

theorem variation_raw (ha : 0 < a) (he : 0 ≤ ε)
    (hx : ∀ j < n, 0 ≤ x j) (hv : ∀ j ≤ n, 0 ≤ v j)
    (hf : ∀ j < n, 0 ≤ f j)
    (hs : ∀ j < n, v (j+1) ≤ (a + ε*x j) * v j + f j) :
    v n ≤ exp (ε * (∑ j ∈ range n, x j) / a) * convolution a (v 0) f n := by
  induction n with
  | zero => simp [convolution]
  | succ n ih =>
    have hi := ih (fun j hj => hx j (by omega)) (fun j hj => hv j (by omega))
      (fun j hj => hf j (by omega)) (fun j hj => hs j (by omega))
    have hn := hv n (by omega)
    have hx' := hx n (by omega)
    have hf' := hf n (by omega)
    have ht : 0 ≤ ∑ j ∈ range n, x j :=
      sum_nonneg fun j hj => hx j (by have := mem_range.mp hj; omega)
    have he' := exp_pos (ε * x n / a)
    have hz : 1 ≤ exp (ε * (∑ j ∈ range n, x j) / a) * exp (ε*x n/a) := by
      rw [← exp_add,one_le_exp_iff]
      positivity
    rw [sum_range_succ,mul_add ε,add_div,exp_add,convolution_succ]
    refine (hs n (by omega)).trans ?_
    calc
      _ ≤ (a*exp (ε*x n/a)) * (exp (ε*(∑ j ∈ range n, x j)/a) * convolution a (v 0) f n)
          + (exp (ε*(∑ j ∈ range n, x j)/a) * exp (ε*x n/a)) * f n := by
        apply add_le_add
        · exact mul_le_mul (exponential_step ha _) hi hn (by positivity)
        · simpa using mul_le_mul_of_nonneg_right hz hf'
      _ = _ := by ring

theorem variation (ha : 0 < a) (he : 0 ≤ ε)
    (hx : ∀ j < n, 0 ≤ x j) (hv : ∀ j ≤ n, 0 ≤ v j)
    (hf : ∀ j < n, 0 ≤ f j)
    (hs : ∀ j < n, v (j+1) ≤ (a + ε*x j) * v j + f j)
    (hr : ∑ j ∈ range n, x j ≤ R) :
    v n ≤ exp (ε*R/a) * convolution a (v 0) f n := by
  refine (variation_raw ha he hx hv hf hs).trans ?_
  have h0 := hv 0 (by omega)
  apply mul_le_mul_of_nonneg_right (exp_monotone (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr he) ha.le))
  exact add_nonneg (by positivity)
    (sum_nonneg fun j hj => mul_nonneg (by positivity) (hf j (mem_range.mp hj)))

theorem cross (ha : 0 < a) (he : 0 ≤ ε)
    (hx : ∀ j ≤ n, 0 ≤ x j) (hv : ∀ j ≤ n, 0 ≤ v j)
    (hs : ∀ j < n, v (j+1) ≤ (a + ε*x j) * v j)
    (hr : mass n x ≤ R) (hi : i ≤ n) :
    v i ≤ exp (ε*R/a) * (a^i * v 0) := by
  have hh := variation (v := v) (f := fun _ => 0) ha he
    (fun j hj => hx j (by omega : j ≤ n)) (fun j hj => hv j (by omega))
    (fun _ _ => le_rfl)
    (fun j hj => by simpa using hs j (by omega))
    ((sub_mass hx (by omega : i ≤ n+1)).trans hr)
  simpa [convolution] using hh

/-- In reverse time use the same statement with j counting steps
from the unstable exit. The mixed term costs only the mass of dx. -/
theorem cross_first {dx dv : Seq} (ha : 0 < a) (he : 0 ≤ ε)
    (hx : ∀ j ≤ n, 0 ≤ x j ∧ 0 ≤ dx j) (hv : ∀ j ≤ n, 0 ≤ v j ∧ 0 ≤ dv j)
    (hs : ∀ j < n, v (j+1) ≤ (a + ε*x j) * v j)
    (hd : ∀ j < n, dv (j+1) ≤ (a + ε*x j) * dv j + ε*v j*dx j)
    (hr : mass n (x+dx) ≤ R) (hi : i ≤ n) :
    v i + dv i ≤ exp (ε*R/a) * (a^i * (v 0 + dv 0)) := by
  refine cross (v := v+dv) (x := x+dx) ha he
    (fun j hj => add_nonneg (hx j hj).1 (hx j hj).2)
    (fun j hj => add_nonneg (hv j hj).1 (hv j hj).2) ?_ hr hi
  intro j hj
  have hp := (hv j hj.le).2
  have hq := (hx j hj.le).2
  simp only [Pi.add_apply]
  linarith [hs j hj, hd j hj, show 0 ≤ ε * dx j * dv j by positivity]

#print axioms relative_product
#print axioms variation
#print axioms cross_first
end
end Closing.Passage

