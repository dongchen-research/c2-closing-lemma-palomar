module

public import ClosingVerification.PassageMixed
public import ClosingVerification.PassageClock

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! The weak coordinate recurrence on values and first variations. -/
noncomputable section
namespace Closing.Saddle.Centered
open Passage Set ContinuousLinearMap
open scoped NNReal
set_option maxHeartbeats 1400000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ε : ℝ≥0}
variable {Y L T Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {u : Space Y L T Z → Space Y L T Z}

/-- The pair norm is the maximum of the value and first derivative.
It allows application of the scalar recurrence to both at once. -/
def jetAt (g : E → F) (b : E) : F × (E →L[ℝ] F) := (g b, fderiv ℝ g b)

theorem jetAt_size (g : E → F) (b : E) : ‖g b‖ ≤ ‖jetAt g b‖ := by
  rw [jetAt,Prod.norm_def]
  exact le_max_left _ _

theorem jetAt_op (g : E → F) (b v : E) : ‖fderiv ℝ g b v‖ ≤ ‖jetAt g b‖ * ‖v‖ := by
  apply (le_opNorm _ _).trans
  rw [jetAt,Prod.norm_def]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

theorem weak_jet (h : Centered u ε) (p : FlatPlanes u)
    {s : E → Y × L} {t : E → T} {z : E → Z} {b : E}
    (hs : DifferentiableAt ℝ s b) (ht : DifferentiableAt ℝ t b) (hz : DifferentiableAt ℝ z b) :
    ‖jetAt (fun a => (u (s a,t a,z a)).2.1) b‖ ≤ 2 * ε *
       (‖jetAt (fun a => (s a,t a,z a)) b‖ * ‖jetAt t b‖ + ‖jetAt s b‖ * ‖jetAt z b‖) := by
  let x := fun a => (s a,t a,z a)
  have hx : DifferentiableAt ℝ x b := hs.prodMk (ht.prodMk hz)
  have hv (v : E) :
      fderiv ℝ x b v = (fderiv ℝ s b v, fderiv ℝ t b v, fderiv ℝ z b v) := by
    unfold x
    rw [hs.fderiv_prodMk (ht.prodMk hz),ht.fderiv_prodMk hz]
    rfl
  rw [jetAt,Prod.norm_def]
  apply max_le
  · apply (h.weak_value p (x b)).trans
    refine mul_le_mul (by linarith [ε.coe_nonneg]) (add_le_add ?_ ?_) (by positivity)
      (by positivity)
    · exact mul_le_mul (jetAt_size x b) (jetAt_size t b) (norm_nonneg _) (norm_nonneg _)
    · exact mul_le_mul (jetAt_size s b) (jetAt_size z b) (norm_nonneg _) (norm_nonneg _)
  · change ‖fderiv ℝ ((fun y => (u y).2.1) ∘ x) b‖ ≤ _
    rw [fderiv_comp b (df h.weak_component.smooth (x b)) hx]
    apply opNorm_le_bound _ (by positivity)
    intro v
    apply (h.weak_derivative p (x b) (fderiv ℝ x b v)).trans
    have h₁ : ‖(x b).2.1‖ * ‖fderiv ℝ x b v‖ ≤ ‖jetAt t b‖ * (‖jetAt x b‖ * ‖v‖) :=
      mul_le_mul (jetAt_size t b) (jetAt_op x b v) (norm_nonneg _) (norm_nonneg _)
    have h₂ : ‖x b‖ * ‖(fderiv ℝ x b v).2.1‖ ≤ ‖jetAt x b‖ * (‖jetAt t b‖ * ‖v‖) := by
      rw [hv v]
      exact mul_le_mul (jetAt_size x b) (jetAt_op t b v) (norm_nonneg _) (norm_nonneg _)
    have h₃ : ‖(x b).2.2‖ * ‖(fderiv ℝ x b v).1‖ ≤ ‖jetAt z b‖ * (‖jetAt s b‖ * ‖v‖) := by
      rw [hv v]
      exact mul_le_mul (jetAt_size z b) (jetAt_op s b v) (norm_nonneg _) (norm_nonneg _)
    have h₄ : ‖(x b).1‖ * ‖(fderiv ℝ x b v).2.2‖ ≤ ‖jetAt s b‖ * (‖jetAt z b‖ * ‖v‖) := by
      rw [hv v]
      exact mul_le_mul (jetAt_size s b) (jetAt_op z b v) (norm_nonneg _) (norm_nonneg _)
    apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄)
      ε.coe_nonneg).trans
    apply le_of_eq
    dsimp only [x]
    ring

#print axioms weak_jet


theorem jetAt_smul {g : E → F} {b : E} (hg : DifferentiableAt ℝ g b) (r : ℝ) :
    jetAt (fun a => r • g a) b = r • jetAt g b :=
  Prod.ext rfl (hg.hasFDerivAt.const_smul r).fderiv

theorem jetAt_affine {g d : E → F} {b : E} (hg : DifferentiableAt ℝ g b)
    (hd : DifferentiableAt ℝ d b) (r : ℝ) :
    jetAt (fun a => r • g a + d a) b - r • jetAt g b = jetAt d b := by
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm]
  exact Prod.ext rfl ((hg.hasFDerivAt.const_smul r).add hd.hasFDerivAt).fderiv

/-- The actual weak recurrence gives a signed error bound in the scaled
boundary data.  The factor K bounds the product of the stable and fast
constants, independent of the duration. -/
theorem weak_jet_t (h : Centered u ε) (p : FlatPlanes u)
    {s : ℕ → E → Y × L} {t : ℕ → E → T} {z : ℕ → E → Z} {τ : E → T} {b : E}
    {n : ℕ} {R A β σ K : ℝ} (ha : 1 ≤ A) (hb : 0 < β) (hsig : 0 ≤ σ)
    (hσ : A*σ < β) (hk : 1 ≤ K)
    (hs : ∀ j < n, DifferentiableAt ℝ (s j) b) (ht : ∀ j < n, DifferentiableAt ℝ (t j) b)
    (hz : ∀ j < n, DifferentiableAt ℝ (z j) b) (hτ : DifferentiableAt ℝ τ b)
    (hstep : ∀ j < n, t (j+1) = fun a => (-A) • t j a + (u (s j a,t j a,z j a)).2.1)
    (hend : t n = fun a => (-β)^n • τ a)
    (hc : ∀ j < n, ‖jetAt (s j) b‖ * ‖jetAt (z j) b‖ ≤ K * (β^j*σ^(n-j)))
    (hr : ∑ j ∈ Finset.range n, ‖jetAt (fun a => (s j a,t j a,z j a)) b‖ ≤ R)
    (hsmall : 2*ε*K*R ≤ 1/2) :
    ‖(A^n/β^n) • jetAt (t 0) b - jetAt τ b‖ ≤ Real.exp (2*(2*ε*K)*R) *
      (2*(2*ε*K)*(R * ‖jetAt τ b‖ + ((A*σ/β)/(1-A*σ/β)))) := by
  have hk₀ : 0 ≤ K := zero_le_one.trans hk
  refine Passage.weak_t (fun j => jetAt (t j) b) (jetAt τ b)
    (x := fun j => ‖jetAt (fun a => (s j a,t j a,z j a)) b‖) ha (by positivity)
    hb hsig hσ (fun _ _ => norm_nonneg _) hr hsmall ?_ ?_
  · intro j hj
    have hd : DifferentiableAt ℝ (fun a => (u (s j a,t j a,z j a)).2.1) b :=
      (df h.weak_component.smooth _).comp b ((hs j hj).prodMk ((ht j hj).prodMk (hz j hj)))
    rw [hstep j hj,jetAt_affine (ht j hj) hd]
    refine (h.weak_jet p (hs j hj) (ht j hj) (hz j hj)).trans ?_
    rw [mul_assoc (2*ε : ℝ) K,mul_add K]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left (by positivity) hk)
      (hc j hj)) (by positivity)
  · rw [hend,jetAt_smul hτ]

#print axioms weak_jet_t
end Closing.Saddle.Centered

