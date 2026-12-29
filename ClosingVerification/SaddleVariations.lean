module

public import ClosingVerification.SaddleRegularity

@[expose] public section
/-! Solving the infinite variational equations on two weighted spaces.
A local estimate suffices for each contraction. Comparing solutions on
the larger space yields the second-order Lipschitz bound. -/
noncomputable section
namespace Closing.Saddle.Local
open scoped NNReal BoundedContinuousFunction
open Filter Topology
variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {w : ℕ → ℝ} {k : ℝ} {H : Operator P E}
variable {C : ℝ}

def inflate (w : ℕ → ℝ) (X : ℕ →ᵇ E) (i : ℕ) := w i • X i

theorem scaled (h : Estimate H w k) (p : P) (X Y : ℕ →ᵇ E) (i : ℕ) :
    ‖H p (inflate w X) i - H p (inflate w Y) i‖ ≤ w i * (k * dist X Y) := by
  refine h.small p _ _ _ _ dist_nonneg (fun j _ => ?_)
  rw [inflate,inflate,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (h.pos j),
    ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist j) (h.pos j).le

def scaledOp (h : Estimate H w k) (p : P)
    (b : ∀ i, ‖H p 0 i‖ ≤ w i * C) (X : ℕ →ᵇ E) : ℕ →ᵇ E :=
  let F := fun i => (w i)⁻¹ • H p (inflate w X) i
  let bd : ∀ i, ‖F i‖ ≤ k * dist X 0 + C := fun i => by
    have hs := scaled h p X 0 i
    have hz : inflate w (0 : ℕ →ᵇ E) = 0 := by funext j; simp [inflate]
    rw [hz] at hs
    unfold F
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (h.pos i)),inv_mul_le_iff₀ (h.pos i)]
    rw [mul_add]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hs (b i))
  BoundedContinuousFunction.mkOfDiscrete F ((k * dist X 0 + C) + (k * dist X 0 + C))
    fun i j => by rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (add_le_add (bd i) (bd j))

theorem weighted_solution [CompleteSpace E] (h : Estimate H w k) (p : P)
    (b : ∀ i, ‖H p 0 i‖ ≤ w i * C) :
    ∃ X : ℕ → E, (∀ i, X i = H p X i) ∧ ∃ B, 0 ≤ B ∧ ∀ i, ‖X i‖ ≤ w i * B := by
  let κ : ℝ≥0 := ⟨k,h.nonneg⟩
  have con : ContractingWith κ (scaledOp h p b) := by
    refine ⟨h.lt,lipschitzWith_iff_dist_le_mul.mpr fun X Y =>
      BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr fun i => ?_⟩
    change dist ((w i)⁻¹ • H p (inflate w X) i) ((w i)⁻¹ • H p (inflate w Y) i) ≤ k * dist X Y
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (h.pos i)),
      inv_mul_le_iff₀ (h.pos i)]
    exact scaled h p X Y i
  let X := ContractingWith.fixedPoint _ con
  have eq : scaledOp h p b X = X := con.fixedPoint_isFixedPt
  refine ⟨inflate w X,fun i => ?_,‖X‖,norm_nonneg _,fun i => ?_⟩
  · change w i • (X i) = _
    conv_lhs => rw [← eq]
    change w i • ((w i)⁻¹ • H p (inflate w X) i) = _
    rw [smul_inv_smul₀ (h.pos i).ne']
  · rw [inflate,norm_smul,Real.norm_eq_abs,abs_of_pos (h.pos i)]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm _ _) (h.pos i).le

omit [NormedSpace ℝ E] in
/-- A supersolution comparison via a decaying geometric tail. -/
theorem comparison (h : Estimate H w k) (p : P) {X Y : ℕ → E}
    (sol : ∀ i, X i = H p X i) {B : ℝ} (hb : 0 ≤ B)
    (b : ∀ i, ‖X i - Y i‖ ≤ w i * B) (hc : 0 ≤ C)
    (step : ∀ Z, (∀ i, ‖Z i - Y i‖ ≤ w i * C) → ∀ i, ‖H p Z i - Y i‖ ≤ w i * C)
    (i : ℕ) : ‖X i - Y i‖ ≤ w i * C := by
  let Z := fun j : ℕ => (H p)^[j] Y
  have z0 : Z 0 = Y := rfl
  have zs (j : ℕ) : Z (j+1) = H p (Z j) := Function.iterate_succ_apply' _ _ _
  have base (n : ℕ) : ∀ j, ‖Z n j - Y j‖ ≤ w j * C := by
    induction n with
    | zero => intro j; rw [z0,sub_self,norm_zero]; exact mul_nonneg (h.pos j).le hc
    | succ n ih => rw [zs]; exact step _ ih
  have hk := h.nonneg
  have bd (n : ℕ) : ∀ j, ‖X j - Z n j‖ ≤ w j * (k^n * B) := by
    induction n with
    | zero => simpa only [z0,pow_zero,one_mul] using b
    | succ n ih =>
      intro j
      rw [zs,sol j,pow_succ',mul_assoc]
      exact h.small _ _ _ _ _ (by positivity) (fun l _ => ih l)
  have ht := (((tendsto_pow_atTop_nhds_zero_of_lt_one hk h.lt).mul_const B).const_mul
    (w i)).add_const (w i * C)
  simpa using ge_of_tendsto' ht (fun n =>
    (norm_sub_le_norm_sub_add_norm_sub (X i) (Z n i) (Y i)).trans (add_le_add (bd n i) (base n i)))

theorem bounded_solution [CompleteSpace E] (h : Estimate H w k) (p : P) (hc : 0 ≤ C)
    (step : ∀ Z, (∀ i, ‖Z i‖ ≤ w i * C) → ∀ i, ‖H p Z i‖ ≤ w i * C) :
    ∃ X : ℕ → E, (∀ i, X i = H p X i) ∧ ∀ i, ‖X i‖ ≤ w i * C := by
  obtain ⟨X,sol,B,hb,b⟩ := weighted_solution h p (step 0 fun i =>
    by simpa using mul_nonneg (h.pos i).le hc)
  refine ⟨X,sol,fun i => ?_⟩
  simpa using comparison h p (Y:=0) sol hb (by simpa using b) hc
    (by simpa using step) i

#print axioms bounded_solution
end Closing.Saddle.Local
