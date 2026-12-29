module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! Section 4. Estimates in the discrete sum norm. The sums include
both ends of a passage of arbitrary length, including length zero. -/
namespace Closing.Passage
open Finset Real
noncomputable section

abbrev Seq := ℕ → ℝ
def mass (n : ℕ) (x : Seq) := ∑ i ∈ range (n+1), x i

variable {x s u f : Seq} {n i : ℕ} {q R ε : ℝ}

theorem sub_mass (hx : ∀ j ≤ n, 0 ≤ x j) (hi : i ≤ n+1) :
    ∑ j ∈ range i, x j ≤ mass n x :=
  sum_le_sum_of_subset_of_nonneg (range_mono hi) fun j hj _ => hx j (by simpa using hj)

theorem point_mass (hx : ∀ j ≤ n, 0 ≤ x j) (hi : i ≤ n) :
    x i ≤ mass n x :=
  single_le_sum (f := x) (fun j hj => hx j (by simpa using hj)) (mem_range.mpr (by omega))

theorem sum_sq (hx : ∀ j ≤ n, 0 ≤ x j) (hR : mass n x ≤ R) :
    ∑ j ∈ range n, (x j)^2 ≤ R^2 := by
  have hR' : 0 ≤ R := (hx 0 (by omega)).trans ((point_mass hx (by omega : 0 ≤ n)).trans hR)
  calc
    _ ≤ ∑ i ∈ range n, R * x i := by
      apply sum_le_sum
      intro i hi
      have hi' : i ≤ n := le_of_lt (mem_range.mp hi)
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((point_mass hx hi').trans hR) (hx i hi')
    _ ≤ R^2 := by
      rw [← mul_sum,sq]
      exact mul_le_mul_of_nonneg_left ((sub_mass hx (by omega : n ≤ n+1)).trans hR) hR'

/-- Absorption in the full sum norm from the two local inequalities
added together. Boundary terms are inserted exactly once. -/
theorem two_ends (hq : 0 ≤ q) (hlt : q < 1)
    (hx : ∀ i ≤ n, 0 ≤ s i + u i)
    (step : ∀ i < n, s (i+1) + u i ≤ q*(s i + u i) + f i)
    (hF : s 0 + u n + ∑ i ∈ range n, f i ≤ R) :
    mass n (s + u) ≤ R / (1-q) := by
  have hh := sum_le_sum (s := range n) fun i hi => step i (mem_range.mp hi)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hh
  have hm : mass n (s+u) = (∑ i ∈ range n, s (i+1)) + s 0 +
      ((∑ i ∈ range n, u i) + u n) := by
    simp only [mass,Pi.add_apply,sum_add_distrib,sum_range_succ' s,sum_range_succ u]
  have he : ∑ i ∈ range n, (s i + u i) ≤ mass n (s+u) :=
    sub_mass (x := s+u) hx (by omega)
  rw [le_div_iff₀ (by linarith : 0 < 1-q)]
  linarith [mul_le_mul_of_nonneg_left he hq]

/-- Norm bounds on the position, first variation and second variation.
The forcing of the second variation is quadratic in the first. -/
structure Variations (n : ℕ) (q ε R : ℝ) where
  s : Seq
  u : Seq
  ds : Seq
  du : Seq
  dds : Seq
  ddu : Seq
  nonneg : ∀ i ≤ n, 0 ≤ s i ∧ 0 ≤ u i ∧ 0 ≤ ds i ∧ 0 ≤ du i ∧ 0 ≤ dds i ∧ 0 ≤ ddu i
  boundary : s 0 + u n ≤ R ∧ ds 0 + du n ≤ R ∧ dds 0 + ddu n = 0
  step : ∀ i < n, s (i+1) + u i ≤ q*(s i+u i)
  first : ∀ i < n, ds (i+1) + du i ≤ q*(ds i+du i)
  second : ∀ i < n, dds (i+1) + ddu i ≤ q*(dds i+ddu i) + ε*(ds i + du i)^2

theorem variation_bounds (hq : 0 ≤ q) (hlt : q < 1) (he : 0 ≤ ε)
    (v : Variations n q ε R) :
    mass n (v.s+v.u) ≤ R / (1-q) ∧
    mass n (v.ds+v.du) ≤ R / (1-q) ∧
    mass n (v.dds+v.ddu) ≤ ε * (R / (1-q))^2 / (1-q) := by
  have h0 (i) (hi : i ≤ n) : 0 ≤ v.s i + v.u i := by
    obtain ⟨a,b,_⟩ := v.nonneg i hi
    exact add_nonneg a b
  have h1 (i) (hi : i ≤ n) : 0 ≤ v.ds i + v.du i := by
    obtain ⟨_,_,a,b,_⟩ := v.nonneg i hi
    exact add_nonneg a b
  have h2 (i) (hi : i ≤ n) : 0 ≤ v.dds i + v.ddu i := by
    obtain ⟨_,_,_,_,a,b⟩ := v.nonneg i hi
    exact add_nonneg a b
  have hf := two_ends (f := fun _ => 0) hq hlt h1
    (fun i hi => by simpa using v.first i hi) (R := R) (by simpa using v.boundary.2.1)
  refine ⟨two_ends (f := fun _ => 0) hq hlt h0 (fun i hi => by simpa using v.step i hi)
    (by simpa using v.boundary.1),hf,?_⟩
  refine two_ends (f := fun i => ε*(v.ds i + v.du i)^2) hq hlt h2 v.second ?_
  rw [v.boundary.2.2,zero_add,← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_sq (x := v.ds+v.du) h1 hf) he

theorem geometric (hq : 0 ≤ q) (hlt : q < 1) (n : ℕ) :
    (∑ i ∈ range n, q^i) ≤ 1 / (1-q) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-q)]
  linarith [geom_sum_mul q n,pow_nonneg hq n]

#print axioms two_ends
#print axioms variation_bounds
end
end Closing.Passage

