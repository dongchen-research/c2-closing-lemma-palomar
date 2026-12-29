module

public import ClosingVerification.PassageHessian

@[expose] public section
/-! Weak clock estimates for arbitrary durations. E may contain both
a value and its boundary derivative. The signed powers are retained
until the last step where the prescribed final sign cancels. -/
namespace Closing.Passage
open Finset Real
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {β ε A σ R : ℝ} {x : Seq}

theorem stable_clock (O : E ≃ₗᵢ[ℝ] E) (Y : ℕ → E) (hb : 0 < β) (_he : 0 ≤ ε)
    (hs : ∀ j < n, ‖Y (j+1) - (-β) • (O (Y j))‖ ≤ ε*β^j*x j) :
    ‖Y n - (-β)^n • (O^[n] (Y 0))‖ ≤ β^n * (ε/β) * (∑ j ∈ range n, x j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun j hj => hs j (by omega))
    rw [sum_range_succ,pow_succ' (-β),Function.iterate_succ_apply',mul_smul,← O.map_smul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((-β) • O (Y n)) _).trans ?_
    rw [← smul_sub, ← map_sub,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hb,O.norm_map]
    apply (add_le_add (hs n (by omega)) (mul_le_mul_of_nonneg_left h hb.le)).trans
    apply le_of_eq
    rw [pow_succ]
    field_simp
    ring

theorem weak_Y (O : E ≃ₗᵢ[ℝ] E) (Y : ℕ → E) (hb : 0 < β) (he : 0 ≤ ε)
    (hr : ∑ j ∈ range n, x j ≤ R)
    (hs : ∀ j < n, ‖Y (j+1) - (-β) • (O (Y j))‖ ≤ ε*β^j*x j) :
    ‖(((-β)^n)⁻¹) • (O.symm^[n] (Y n)) - Y 0‖ ≤ ε/β * R := by
  have hm (u v : E) : ‖O.symm^[n] u - O.symm^[n] v‖ = ‖u-v‖ := by
    rw [← dist_eq_norm,← dist_eq_norm]
    clear hr hs
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ v,O.symm.isometry.dist_eq,ih]
  have hl (a : ℝ) (u : E) : O.symm^[n] (a • (O^[n] u)) = a • u := by
    clear hr hs hm
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply O.symm,Function.iterate_succ_apply' O,O.symm.map_smul,
        O.symm_apply_apply,ih]
  have h := stable_clock O Y hb he hs
  rw [← hm,hl] at h
  have hn : (-β)^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hb.ne')
  rw [show (((-β)^n)⁻¹) • (O.symm^[n] (Y n)) - Y 0 =
      (((-β)^n)⁻¹) • (O.symm^[n] (Y n) - (-β)^n • Y 0) by
    rw [smul_sub,inv_smul_smul₀ hn],norm_smul,Real.norm_eq_abs,abs_inv,abs_pow,abs_neg,
    abs_of_pos hb,inv_mul_le_iff₀ (by positivity : 0 < β^n)]
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hr (by positivity))

/-- Aσ < β makes the mixed weak and fast error summable after the
weak scale is removed. The exponent on A here is n-j, one larger
than in the unnormalized switch equation. -/
theorem mixed_budget (ha : 0 < A) (hb : 0 < β) (hs : 0 ≤ σ)
    (h : A*σ < β) (n : ℕ) :
    ∑ j ∈ range n, A^(n-j) * (β^j*σ^(n-j)) ≤
      β^n * ((A*σ/β)/(1-A*σ/β)) := by
  have hr : A*σ/β < 1 := (div_lt_one hb).mpr h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (reflected_geometric (by positivity : 0 ≤ A*σ/β) hr n) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  apply le_of_eq
  have he : β^n = β^j*β^(n-j) := by rw [← pow_add,Nat.add_sub_of_le (mem_range.mp hj).le]
  rw [he,div_pow,mul_pow]
  field_simp

theorem weak_step (t : ℕ → E) (ha : 1 ≤ A) (he : 0 ≤ ε)
    (hb : 0 < β) (hs : 0 ≤ σ) {j : ℕ} (hj : j < n) (hx : 0 ≤ x j)
    (hsmall : ε*x j ≤ 1/2)
    (h : ‖t (j+1) - (-A) • t j‖ ≤ ε*(x j*‖t j‖ + β^j*σ^(n-j))) :
    let v := fun k => ‖(-A)^(n-k) • t k - t n‖
    v j ≤ (1+2*ε*x j)*v (j+1) +
      2*ε*(x j*‖t n‖ + A^(n-j)*(β^j*σ^(n-j))) := by
  intro v
  have hap : 0 < A := by linarith
  have heq : A^(n-(j+1)) ≤ A^(n-j) := pow_le_pow_right₀ ha (by omega)
  have hd : ‖(-A)^(n-(j+1)) • t (j+1) - (-A)^(n-j) • t j‖ ≤
      A^(n-j)*(ε*(x j*‖t j‖ + β^j*σ^(n-j))) := by
    rw [show (-A)^(n-j) = (-A)^(n-(j+1)) * (-A) by
      rw [← pow_succ,show n-(j+1)+1=n-j by omega],mul_smul,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_pow,abs_neg,abs_of_pos hap]
    exact mul_le_mul heq h (norm_nonneg _) (by positivity)
  have hw : A^(n-j)*‖t j‖ ≤ v j + ‖t n‖ := by
    have hm := norm_le_norm_sub_add ((-A)^(n-j) • t j) (t n)
    rw [norm_smul,Real.norm_eq_abs,abs_pow,abs_neg,abs_of_pos hap] at hm
    exact hm
  have hz : v j ≤ v (j+1) + ε*x j*(v j + ‖t n‖) + ε*A^(n-j)*(β^j*σ^(n-j)) := by
    have hm := norm_sub_le_norm_sub_add_norm_sub ((-A)^(n-j) • t j)
      ((-A)^(n-(j+1)) • t (j+1)) (t n)
    rw [norm_sub_rev ((-A)^(n-j) • t j) ((-A)^(n-(j+1)) • t (j+1))] at hm
    unfold v at *
    linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ ε*x j by positivity)]
  have hp : 0 ≤ ε*(x j*‖t n‖ + A^(n-j)*(β^j*σ^(n-j))) := by positivity
  have hp' : 0 ≤ v (j+1) := norm_nonneg _
  rcases le_total (v j) (v (j+1)) with hle | hle
  · linarith [show 0 ≤ ε*x j*v (j+1) by positivity]
  · linarith [mul_le_mul_of_nonneg_right hsmall (sub_nonneg.mpr hle)]

/-- Arbitrary unstable terminal data. -/
theorem weak_unscaled (t : ℕ → E) (ha : 1 ≤ A) (he : 0 ≤ ε)
    (hb : 0 < β) (hs : 0 ≤ σ) (hσ : A*σ < β)
    (hx : ∀ j < n, 0 ≤ x j) (hr : ∑ j ∈ range n, x j ≤ R)
    (hsmall : ε*R ≤ 1/2)
    (h : ∀ j < n, ‖t (j+1) - (-A) • t j‖ ≤ ε*(x j*‖t j‖ + β^j*σ^(n-j))) :
    ‖(-A)^n • t 0 - t n‖ ≤ exp (2*ε*R) *
      (2*ε*(R * ‖t n‖ + β^n*((A*σ/β)/(1-A*σ/β)))) := by
  let v := fun k => ‖(-A)^(n-k) • t k - t n‖
  let f := fun j => 2*ε*(x j*‖t n‖ + A^(n-j)*(β^j*σ^(n-j)))
  have hap : 0 < A := by linarith
  have hf (j) (hj : j < n) : 0 ≤ f j := by
    have := hx j hj
    unfold f
    positivity
  have hsm (j) (hj : j < n) : ε*x j ≤ 1/2 := by
    have hj' : x j ≤ R := (single_le_sum (f := x)
      (fun i hi => hx _ (mem_range.mp hi)) (mem_range.mpr hj)).trans hr
    exact (mul_le_mul_of_nonneg_left hj' he).trans hsmall
  have ht := reverse_variation (v := v) (a := 1) (ε := 2*ε) (by norm_num) (by positivity)
    hx (fun _ _ => norm_nonneg _) hf
    (fun j hj => weak_step t ha he hb hs hj (hx j hj) (hsm j hj) (h j hj)) hr
  have hz : v n = 0 := by simp [v]
  rw [hz,div_one,mul_zero,zero_add] at ht
  change ‖(-A)^(n-0) • t 0 - t n‖ ≤ _
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [f,one_pow,one_mul,← mul_sum,sum_add_distrib,← sum_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) (mixed_budget hap hb hs hσ n))
      (by positivity)

/-- The two alternating signs cancel for tₙ = (−β)ⁿ τ. Taking E to
be the space of first jets proves the same estimate on values and
first variations whenever the local remainder estimate holds there. -/
theorem weak_t (t : ℕ → E) (τ : E) (ha : 1 ≤ A) (he : 0 ≤ ε)
    (hb : 0 < β) (hs : 0 ≤ σ) (hσ : A*σ < β)
    (hx : ∀ j < n, 0 ≤ x j) (hr : ∑ j ∈ range n, x j ≤ R)
    (hsmall : ε*R ≤ 1/2)
    (h : ∀ j < n, ‖t (j+1) - (-A) • t j‖ ≤ ε*(x j*‖t j‖ + β^j*σ^(n-j)))
    (hend : t n = (-β)^n • τ) :
    ‖(A^n/β^n) • t 0 - τ‖ ≤ exp (2*ε*R) *
      (2*ε*(R * ‖τ‖ + ((A*σ/β)/(1-A*σ/β)))) := by
  have hh := weak_unscaled t ha he hb hs hσ hx hr hsmall h
  have heq : (-A)^n = (-β)^n * (A^n/β^n) := by
    rw [← div_pow,← mul_pow,show -β*(A/β) = -A by field_simp]
  rw [hend,heq,mul_smul,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,
    abs_pow,abs_neg,abs_of_pos hb] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < β^n)
  linarith

#print axioms weak_Y
#print axioms weak_unscaled
#print axioms weak_t
#print axioms mixed_budget
#print axioms weak_step
end
end Closing.Passage

