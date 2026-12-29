module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

@[expose] public section
/-! A discrete planar intermediate value theorem. Sum the discrete
one-form u dv around the elementary squares. When u or v is constant
on a square, its contribution is zero. The prescribed boundary gives
total circulation of absolute value one. -/
namespace Closing.Tuning.Grid
open Finset

abbrev Label := ℕ → ℕ → ℤ

def flat (u : Label) (i j : ℕ) : Prop :=
  u i j = u (i+1) j ∧ u i j = u i (j+1) ∧ u i j = u (i+1) (j+1)

def dx (u v : Label) (i j : ℕ) := u i j * (v (i+1) j - v i j)
def dy (u v : Label) (i j : ℕ) := u i j * (v i (j+1) - v i j)

theorem cell (u v : Label) (i j : ℕ) (h : flat u i j ∨ flat v i j) :
    dy u v (i+1) j - dy u v i j = dx u v i (j+1) - dx u v i j := by
  unfold dy dx
  rcases h with ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,h₃⟩
  · rw [← h₁,← h₂]
    ring
  · rw [← h₁,← h₂,← h₃]
    ring

theorem mixed (n : ℕ) (u v : Label)
    (left : ∀ j ≤ n, u 0 j = 1) (right : ∀ j ≤ n, u n j = 0)
    (bottom : ∀ i ≤ n, v i 0 = 1) (top : ∀ i ≤ n, v i n = 0) :
    ∃ i < n, ∃ j < n, ¬flat u i j ∧ ¬flat v i j := by
  by_contra! h
  have hcell (i : ℕ) (hi : i ∈ range n) (j : ℕ) (hj : j ∈ range n) :
      dy u v (i+1) j - dy u v i j = dx u v i (j+1) - dx u v i j :=
    cell u v i j (or_iff_not_imp_left.mpr (h i (mem_range.mp hi) j (mem_range.mp hj)))
  have hs := Finset.sum_congr (rfl : range n = range n) (fun i hi =>
    Finset.sum_congr (rfl : range n = range n) (hcell i hi))
  rw [Finset.sum_comm] at hs
  have hy (j : ℕ) (hj : j ∈ range n) :
      (∑ i ∈ range n, (dy u v (i+1) j - dy u v i j)) = -(v 0 (j+1) - v 0 j) := by
    rw [Finset.sum_range_sub (fun i => dy u v i j)]
    simp [dy,right j (mem_range.mp hj).le,left j (mem_range.mp hj).le]
  have hx (i : ℕ) (hi : i ∈ range n) :
      (∑ j ∈ range n, (dx u v i (j+1) - dx u v i j)) = 0 := by
    rw [Finset.sum_range_sub (dx u v i)]
    have hi' := mem_range.mp hi
    simp [dx,top i hi'.le,top (i+1) hi',bottom i hi'.le,bottom (i+1) hi']
  rw [Finset.sum_congr rfl hy, Finset.sum_congr rfl hx, Finset.sum_neg_distrib,
    Finset.sum_range_sub, top 0 (Nat.zero_le _), bottom 0 (Nat.zero_le _)] at hs
  simp at hs

#print axioms mixed
end Closing.Tuning.Grid

