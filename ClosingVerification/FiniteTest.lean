module

public import ClosingVerification.Rotation
public import ClosingVerification.Phase

@[expose] public section
/-! Lemma 7.1 for the inverse iterates of an irrational rotation.
Angles are in turns, and neither irrationality nor a quantitative
recurrence condition is imposed on the nearby rotations. -/
open Filter Topology
namespace Closing
open Phase Rotation

variable {M J : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    [FiniteDimensional ℝ M] [FiniteDimensional ℝ J]

theorem lemma_7_1 (A : Response M J Direction) (hd : Detect A)
    {b θ : ℝ} (hb : 0 < b) (hb1 : b < 1) (hθ : Irrational θ) :
    ∃ L : ℕ, ∃ hL : 193 ≤ L, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (b, θ), ∀ z (x : Param M J),
        sumNorm x ≤ C * maxTest A backward p z x L hL := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact lemma71 A hd backward continuous_backward hb hb1 θ (dense_subsequence hθ)

#print axioms lemma_7_1
end Closing
