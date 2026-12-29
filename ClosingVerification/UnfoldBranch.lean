module
public import Mathlib.Analysis.SpecificLimits.Basic

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
/-! Coherent choices of triples in the type-one boxes.
Compactness yields a compatible sequence. Contraction gives uniqueness
and an estimate uniform over the upper-level choice of triple. -/
noncomputable section
open Filter Topology Set
open scoped NNReal

namespace Closing.Unfold

variable {Y : Type} (φ : ℕ → Y → Y)

def down (k : ℕ) : ℕ → Y → Y
  | 0, x => x
  | n+1, x => down k n (φ (k+n) x)

theorem down_bottom (n k : ℕ) (x : Y) :
    down φ k (n+1) x = φ k (down φ (k+1) n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rw [down,ih,show k+(n+1) = k+1+n by omega]
      conv_rhs => rw [down]

/-- An inverse limit of continuous maps on a compact space.
No surjectivity or common fixed point of the individual maps is needed. -/
theorem branch_exists [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [Nonempty Y]
    (hc : ∀ i, Continuous (φ i)) : ∃ w : ℕ → Y, ∀ n, φ n (w (n+1)) = w n := by
  let K (N : ℕ) := {w : ℕ → Y | ∀ n < N, φ n (w (n+1)) = w n}
  have hclosed (N : ℕ) : IsClosed (K N) := by
    have he : K N = ⋂ n, ⋂ _ : n < N, {w : ℕ → Y | φ n (w (n+1)) = w n} := by
      ext w
      simp [K]
    rw [he]
    exact isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_eq ((hc n).comp (continuous_apply (n+1))) (continuous_apply n)
  have hsub (N : ℕ) : K (N+1) ⊆ K N :=
    fun _ h n hn => h n (by omega)
  have hne (N : ℕ) : (K N).Nonempty := by
    obtain ⟨y⟩ := ‹Nonempty Y›
    refine ⟨fun n => down φ n (N-n) y, ?_⟩
    intro n hn
    dsimp only
    rw [show N-n = N-(n+1)+1 by omega,down_bottom]
  obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hsub hne (hclosed 0).isCompact hclosed
  exact ⟨w,fun n => (mem_iInter.mp hw (n+1)) n (Nat.lt_succ_self n)⟩

variable [MetricSpace Y]

theorem down_dist (h : ∀ n, LipschitzWith (1/2 : ℝ≥0) (φ n))
    (k n : ℕ) (x y : Y) :
    dist (down φ k n x) (down φ k n y) ≤ (1/2 : ℝ)^n * dist x y := by
  induction n generalizing x y with
  | zero => simp [down]
  | succ n ih =>
      rw [down,down, pow_succ, mul_assoc]
      exact (ih _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa using (h (k+n)).dist_le_mul x y) (by positivity))

omit [MetricSpace Y] in
theorem down_branch {w : ℕ → Y} (hw : ∀ k, φ k (w (k+1)) = w k)
    (k n : ℕ) : down φ k n (w (k+n)) = w k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [down,← Nat.add_assoc, hw, ih]

variable [CompactSpace Y]

theorem uniform_bound (h : ∀ n, LipschitzWith (1/2 : ℝ≥0) (φ n))
    {w : ℕ → Y} (hw : ∀ k, φ k (w (k+1)) = w k)
    (k n : ℕ) (x : Y) :
    dist (down φ k n x) (w k) ≤ (1/2 : ℝ)^n * Metric.diam (univ : Set Y) := by
  rw [← down_branch φ hw k n]
  exact (down_dist φ h k n x _).trans
    (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem
      isCompact_univ.isBounded (mem_univ _) (mem_univ _)) (by positivity))

theorem down_limit (h : ∀ n, LipschitzWith (1/2 : ℝ≥0) (φ n))
    {w : ℕ → Y} (hw : ∀ k, φ k (w (k+1)) = w k)
    (k : ℕ) (x : ℕ → Y) :
    Tendsto (fun n => down φ k n (x n)) atTop (𝓝 (w k)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => uniform_bound φ h hw k n (x n)) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (Metric.diam (univ : Set Y))

theorem unique_branch [Nonempty Y] (h : ∀ n, LipschitzWith (1/2 : ℝ≥0) (φ n)) :
    ∃! w : ℕ → Y, ∀ n, φ n (w (n+1)) = w n := by
  obtain ⟨w,hw⟩ := branch_exists φ (fun i => (h i).continuous)
  refine ⟨w,hw,?_⟩
  intro v hv
  funext k
  have ht := down_limit φ h hw k (fun n => v (k+n))
  simp only [down_branch φ hv] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

#print axioms unique_branch
#print axioms down_limit
end Closing.Unfold

