module

public import ClosingVerification.BoxFirst

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Uniform discrepancy of a weak block and its derivative from the signed
linear clock on a fixed box. -/
noncomputable section
namespace Closing.Passage
open Finset Saddle.Centered ContinuousLinearMap
set_option maxHeartbeats 950000
variable {E S U X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ε K R β : ℝ}
    {s : ℕ → E → S} {u : ℕ → E → U} {f : S × U → S}

theorem Plane.jet_bound (h : Plane f ε) (he : 0 ≤ ε) {z : E} (i : ℕ)
    (hs : ContDiff ℝ 2 (s i)) (hu : ContDiff ℝ 2 (u i))
    (hb : ‖s i z‖+j1 (s i) z ≤ K) :
    ‖jetAt (f ∘ pair (s i) (u i)) z‖ ≤ ε*K*pathSize s u z i := by
  have h₁ : ‖s i z‖ ≤ K := (le_add_of_nonneg_right (j1_nonneg _ _)).trans hb
  have h₂ : j1 (s i) z ≤ K := (le_add_of_nonneg_left (norm_nonneg _)).trans hb
  have h₃ : ‖(s i z,u i z)‖ ≤ ‖s i z‖ + ‖u i z‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hk := (norm_nonneg _).trans h₁
  have h₄ : ‖(s i z,u i z)‖ + j1 (u i) z ≤ pathSize s u z i :=
    add_le_add h₃ (le_add_of_nonneg_left (j1_nonneg _ _))
  rw [jetAt,Prod.norm_def]
  refine (max_le ?_ ?_).trans (mul_le_mul_of_nonneg_left h₄ (mul_nonneg he hk))
  · apply (h.value he _ _).trans
    rw [mul_right_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ he)
      (le_add_of_nonneg_right (j1_nonneg _ _)) (norm_nonneg _) (by positivity)
  · apply (h.boundary he hs hu z).trans
    rw [mul_add,mul_right_comm ε ‖(s i z,u i z)‖]
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ he)
      (norm_nonneg _)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ he) (j1_nonneg _ _))

theorem signed_jet (O : X ≃ₗᵢ[ℝ] X) {n : ℕ} {x : ℕ → E → X} {e : ℕ → E → X}
    {m : ℕ → ℝ} (hb : 0 < β) (hn : 0 ≤ ε) (z : E)
    (hx : ∀ i < n, DifferentiableAt ℝ (x i) z)
    (hd : ∀ i < n, DifferentiableAt ℝ (e i) z)
    (hs : ∀ i < n, x (i+1) = fun a => (-β) • O (x i a) + e i a)
    (he : ∀ i < n, ‖jetAt (e i) z‖ ≤ ε*β^i*m i) :
    ‖(((-β)^n)⁻¹) • (O.symm^[n] (x n z)) - x 0 z‖ ≤ ε/β * ∑ i ∈ range n, m i ∧
    ∀ v : E, ‖(((-β)^n)⁻¹) • (O.symm^[n] (fderiv ℝ (x n) z v)) - fderiv ℝ (x 0) z v‖ ≤
       ε/β * (∑ i ∈ range n, m i)*‖v‖ := by
  · constructor
    · refine weak_Y (x := m) O (fun i => x i z) hb hn le_rfl ?_
      intro i hi
      rw [hs i hi,add_sub_cancel_left]
      exact (jetAt_size _ z).trans (he i hi)
    · intro v
      rw [show ε/β * (∑ i ∈ range n, m i)*‖v‖ = ε*‖v‖/β*(∑ i ∈ range n, m i) by ring]
      refine weak_Y (x := m) O (fun i => fderiv ℝ (x i) z v) hb (mul_nonneg hn (norm_nonneg v))
        le_rfl ?_
      intro i hi
      have ho := O.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
        (hx i hi).hasFDerivAt
      have hh := ((ho.const_smul (-β)).add (hd i hi).hasFDerivAt).fderiv
      rw [hs i hi]
      have hh' : fderiv ℝ (fun a => (-β) • O (x i a) + e i a) z =
          (-β) • (O.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (x i) z)) +
          fderiv ℝ (e i) z := hh
      rw [hh']
      change ‖(-β) • O (fderiv ℝ (x i) z v) + fderiv ℝ (e i) z v - _‖ ≤ _
      rw [add_sub_cancel_left]
      apply (jetAt_op _ z v).trans
      apply (mul_le_mul_of_nonneg_right (he i hi) (norm_nonneg v)).trans
      apply le_of_eq
      ring


#print axioms signed_jet
end Closing.Passage
