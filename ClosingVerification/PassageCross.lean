module

public import ClosingVerification.PassageVariation

@[expose] public section
/-! Forward and backward rates, mixed derivatives, and reversed
variation-of-constants sums. Here a is the inverse expansion 1/A. -/
namespace Closing.Passage
open Finset Real
noncomputable section

variable {x v f : Seq} {n i : ℕ} {a β R ε C : ℝ}

def rev (n : ℕ) (x : Seq) : Seq := fun j => x (n-j)

theorem rev_mass (n : ℕ) (x : Seq) : mass n (rev n x) = mass n x := by
  simpa [mass,rev] using sum_range_reflect x (n+1)

theorem cross_backward {dx dv : Seq} (ha : 0 < a) (he : 0 ≤ ε)
    (hx : ∀ j ≤ n, 0 ≤ x j ∧ 0 ≤ dx j) (hv : ∀ j ≤ n, 0 ≤ v j ∧ 0 ≤ dv j)
    (hs : ∀ j < n, v j ≤ (a + ε*x (j+1)) * v (j+1))
    (hd : ∀ j < n, dv j ≤ (a + ε*x (j+1)) * dv (j+1) + ε*v (j+1)*dx (j+1))
    (hr : mass n (x+dx) ≤ R) (hi : i ≤ n) :
    v i + dv i ≤ exp (ε*R/a) * (a^(n-i) * (v n + dv n)) := by
  have hh := cross_first (v := rev n v) (dv := rev n dv) (x := rev n x) (dx := rev n dx)
    ha he (fun j _ => hx _ (Nat.sub_le n j)) (fun j _ => hv _ (Nat.sub_le n j))
    (fun j hj => by
      unfold rev
      simpa only [show n - (j+1) + 1 = n-j by omega] using hs (n-(j+1)) (by omega))
    (fun j hj => by
      unfold rev
      simpa only [show n - (j+1) + 1 = n-j by omega] using hd (n-(j+1)) (by omega))
    ((rev_mass n (x+dx)).le.trans hr) (Nat.sub_le n i)
  simpa [rev,Nat.sub_sub_self hi] using hh

theorem mixed (ha : 0 < a) (h1 : a < 1) (hb : 0 < β) (he : 0 ≤ ε)
    (hc : 0 ≤ C) (hx : ∀ j ≤ n, 0 ≤ x j) (hv : ∀ j ≤ n, 0 ≤ v j)
    (hz : v 0 = 0) (hr : mass n x ≤ R)
    (hs : ∀ j < n, v (j+1) ≤ (β + ε*x j) * v j + ε*C*β^j*a^(n-j))
    (hi : i ≤ n) :
    v i ≤ exp (ε*R/β) * (ε*C/β * β^i * (∑ j ∈ range i, a^(n-j))) ∧
    v i ≤ exp (ε*R/β) * (ε*C/β * β^i * (a^(n-i) * (a/(1-a)))) := by
  have hv' := variation (v := v) (f := fun j => ε*C*β^j*a^(n-j)) hb he
    (fun j hj => hx j (by omega)) (fun j hj => hv j (by omega))
    (fun j _ => by positivity) (fun j hj => hs j (by omega))
    ((sub_mass hx (by omega : i ≤ n+1)).trans hr)
  have hsum : convolution β (v 0) (fun j => ε*C*β^j*a^(n-j)) i =
      ε*C/β * β^i * (∑ j ∈ range i, a^(n-j)) := by
    rw [convolution,hz,mul_zero,zero_add,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    conv_rhs => rw [show β^i = β^(i-1-j)*β^j*β by
      rw [← pow_add,← pow_succ,show i-1-j+j+1=i by omega]]
    field_simp
  rw [hsum] at hv'
  refine ⟨hv',hv'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (by positivity))⟩
  have hrw : (∑ j ∈ range i, a^(n-j)) =
      a^(n-i) * (a * (∑ j ∈ range i, a^j)) := by
    rw [← sum_range_reflect (fun j => a^j) i,mul_sum,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [← pow_succ', ← pow_add,show n-i+(i-1-j+1)=n-j by omega]
  rw [hrw]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (geometric ha.le h1 i) ha.le

theorem reverse_variation (ha : 0 < a) (he : 0 ≤ ε)
    (hx : ∀ j < n, 0 ≤ x j) (hv : ∀ j ≤ n, 0 ≤ v j)
    (hf : ∀ j < n, 0 ≤ f j)
    (hs : ∀ j < n, v j ≤ (a + ε*x j) * v (j+1) + f j)
    (hr : ∑ j ∈ range n, x j ≤ R) :
    v 0 ≤ exp (ε*R/a) * (a^n*v n + ∑ j ∈ range n, a^j * f j) := by
  have heq (j : ℕ) (hj : j < n) : n-(j+1) = n-1-j := by omega
  let y := fun j => x (n-1-j)
  let z := fun j => f (n-1-j)
  have ht : ∑ j ∈ range n, y j ≤ R := (sum_range_reflect x n).le.trans hr
  have hh := variation (v := rev n v) (f := z) ha he
    (fun j hj => hx _ (by omega : n-1-j < n)) (fun j hj => hv _ (Nat.sub_le n j))
    (fun j hj => hf _ (by omega : n-1-j < n))
    (fun j hj => by
      dsimp only [rev,z,y]
      rw [heq j hj]
      simpa only [show n-1-j+1=n-j by omega] using hs (n-1-j) (by omega)) ht
  simpa only [rev,z,convolution,Nat.sub_zero,Nat.sub_self,
    sum_range_reflect (fun j => a^j * f j) n] using hh

#print axioms cross_backward
#print axioms mixed
#print axioms reverse_variation
end
end Closing.Passage

