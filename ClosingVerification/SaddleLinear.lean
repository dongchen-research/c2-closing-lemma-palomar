module

public import ClosingVerification.SaddleVariations

@[expose] public section
/-! Contraction passes to linearized equations by differentiating along
affine paths with the same base point. -/
noncomputable section
namespace Closing.Saddle.Local
open Filter Topology
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {w : ℕ → ℝ} {k : ℝ} {H : Operator P E} {J : Operator P (P →L[ℝ] E)}

theorem Estimate.linearized (h : Estimate H w k) (X : P → ℕ → E)
    (lin : ∀ p (Z : ℕ → P →L[ℝ] E) i, HasFDerivAt
      (fun t => H t (fun j => X p j + Z j (t-p)) i) (J p Z i) p) :
    Estimate J w k := by
  refine ⟨h.pos,h.nonneg,h.lt,?_⟩
  intro p Z Y i R hr hb
  have hk := h.nonneg
  have hw := h.pos i
  refine ((lin p Z i).sub (lin p Y i)).le_of_lip' (by positivity) (Eventually.of_forall ?_)
  intro t
  change ‖(H t (fun j => X p j + Z j (t-p)) i - H t (fun j => X p j + Y j (t-p)) i) -
    (H p (fun j => X p j + Z j (p-p)) i - H p (fun j => X p j + Y j (p-p)) i)‖ ≤ _
  simp only [sub_self,map_zero,add_zero,sub_zero]
  rw [mul_assoc,mul_assoc]
  apply h.small _ _ _ _ _ (by positivity)
  intro j hj
  rw [add_sub_add_left_eq_sub, ← mul_assoc]
  exact (Z j - Y j).le_of_opNorm_le (hb j hj) _

theorem preserve_bound {X : P → ℕ → E} {C : ℝ}
    (h : Estimate H w k) (hc : 0 ≤ C)
    (lin : ∀ p (Z : ℕ → P →L[ℝ] E) i, HasFDerivAt
      (fun t => H t (fun j => X p j + Z j (t-p)) i) (J p Z i) p)
    (diff : ∀ p t Y, (∀ i, ‖Y i - X p i‖ ≤ w i * (C * ‖t-p‖)) →
      ∀ i, ‖H t Y i - H p (X p) i‖ ≤ w i * (C * ‖t-p‖))
    (p : P) (Z : ℕ → P →L[ℝ] E)
    (hz : ∀ i, ‖Z i‖ ≤ w i * C) (i : ℕ) : ‖J p Z i‖ ≤ w i * C := by
  refine (lin p Z i).le_of_lip' (mul_nonneg (h.pos i).le hc) (Eventually.of_forall ?_)
  intro t
  simp only [sub_self,map_zero,add_zero]
  rw [mul_assoc]
  apply diff
  intro j
  rw [add_sub_cancel_left, ← mul_assoc]
  exact (Z j).le_of_opNorm_le (hz j) _

#print axioms Estimate.linearized
end Closing.Saddle.Local

