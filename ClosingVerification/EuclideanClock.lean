module

public import ClosingVerification.FiberEstimate
public import ClosingVerification.NominalAngle
public import ClosingVerification.PassageClock

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The reversed Q clock uses the Euclidean norm in the passage estimates.
The chart has the sup norm. Change norms only at the two ends of a bound
so that the constant does not grow with the passage length. -/
noncomputable section
namespace Closing.EuclideanClock
open Angular Local Local.Escape

theorem sup_failure : ‖-rotInv e‖ = 4/5 ∧ ‖e‖ = 1 := by
  constructor
  · apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4/5)).mpr
      intro i
      fin_cases i <;> norm_num [rotInv,e]
    · simpa [rotInv,e,Real.norm_eq_abs] using norm_le_pi_norm (-rotInv e) 1
  · apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
      intro i
      fin_cases i <;> norm_num [e]
    · simpa [e] using norm_le_pi_norm e 0

theorem no_sup_isometry :
    ¬ ∃ O : Clock ≃ₗᵢ[ℝ] Clock, ∀ z, O z = -rotInv z := by
  rintro ⟨O,h⟩
  have he := O.norm_map e
  rw [h,sup_failure.1,sup_failure.2] at he
  norm_num at he

theorem no_sup_bound (β : ℝ) (hb : 0 < β) :
    ¬ ∀ z : Clock, ‖rotInv (β • z)‖ ≤ β * ‖z‖ := by
  intro h
  let z : Clock := ![1,1]
  have hz : ‖z‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro i
    fin_cases i <;> norm_num [z]
  have hu := ((norm_le_pi_norm (rotInv (β • z)) 1).trans (h z)).trans
    (mul_le_mul_of_nonneg_left hz hb.le)
  simp only [Real.norm_eq_abs,abs_le] at hu
  norm_num [rotInv,z] at hu
  linarith

theorem sup_le (z : Clock) : ‖z‖ ≤ ‖zRead z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  exact fun i => PiLp.norm_apply_le (zRead z) i

theorem euclidean_le (z : Clock) : ‖zRead z‖ ≤ 2 * ‖z‖ := by
  have h : ‖zRead z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    rfl
  have h' (i : Fin 2) : z i ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
  nlinarith [h' 0,h' 1,norm_nonneg z]

private theorem rot_neg (z : Clock) : rot (-z) = -rot z := by
  funext i
  fin_cases i <;> simp [rot] <;> ring

private theorem rotInv_neg (z : Clock) : rotInv (-z) = -rotInv z := by
  funext i
  fin_cases i <;> simp [rotInv] <;> ring

private theorem rotInv_add (z w : Clock) : rotInv (z+w) = rotInv z + rotInv w := by
  funext i
  fin_cases i <;> simp [rotInv] <;> ring

private theorem rotInv_smul (t : ℝ) (z : Clock) : rotInv (t • z) = t • rotInv z := by
  funext i
  fin_cases i <;> simp [rotInv] <;> ring

/-- The plane rotation after division by the signed scalar clock. -/
def turn : Concrete.Z ≃ₗᵢ[ℝ] Concrete.Z where
  toFun z := zRead (-rotInv z.ofLp)
  invFun z := zRead (-rot z.ofLp)
  left_inv z := by
    change zRead (-rot (-rotInv z.ofLp)) = z
    rw [rot_neg,rot_right,neg_neg]
    rfl
  right_inv z := by
    change zRead (-rotInv (-rot z.ofLp)) = z
    rw [rotInv_neg,rot_left,neg_neg]
    rfl
  map_add' z w := by
    change zRead (-rotInv (z.ofLp + w.ofLp)) = _
    rw [rotInv_add,neg_add]
    rfl
  map_smul' t z := by
    change zRead (-rotInv (t • z.ofLp)) = _
    rw [rotInv_smul,← smul_neg]
    rfl
  norm_map' z := by
    change ‖-zRead (rotInv z.ofLp)‖ = ‖z‖
    rw [norm_neg,← norm_rot,rot_right]
    rfl

theorem reverse_step (β : ℝ) (z : Clock) :
    zRead (rotInv (β • z)) = (-β) • turn (zRead z) := by
  rw [rotInv_smul,neg_smul]
  change β • zRead (rotInv z) = -(β • -zRead (rotInv z))
  rw [smul_neg,neg_neg]

theorem invQ_step (r : Rates) (x : Model) :
    zRead (r.invQ x).1.2.1 = (-r.b) • turn (zRead x.1.2.1) :=
  reverse_step _ _

theorem invQ_power (r : Rates) (x : Model) (n : ℕ) :
    zRead ((r.invQ^[n]) x).1.2.1 = (-r.b)^n • turn^[n] (zRead x.1.2.1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',invQ_step,ih,map_smul,smul_smul,pow_succ',
      Function.iterate_succ_apply']

theorem phase_power (k : ℕ) :
    turn^[k] (zRead e) = zRead (System.angles (k • (phase : Rotation.Direction))).val := by
  rw [angle_power]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ e,ih]
    rfl

theorem undo_power (k : ℕ) (z : Clock) :
    turn.symm^[k] (zRead z) = zRead ((fun w : Clock => -rot w)^[k] z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ z,ih]
    rfl

theorem turn_power_dist (n : ℕ) (z w : Concrete.Z) :
    dist (turn^[n] z) (turn^[n] w) = dist z w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ w,turn.isometry.dist_eq,ih]

variable (Y : ℕ → Clock) {n : ℕ} {β ε R η : ℝ} {x : Passage.Seq}

private theorem lift_step (hs : ∀ j < n, ‖Y (j+1) - rotInv (β • Y j)‖ ≤ ε*β^j*x j)
    (j : ℕ) (hj : j < n) :
    ‖zRead (Y (j+1)) - (-β) • turn (zRead (Y j))‖ ≤ (2*ε)*β^j*x j := by
  rw [← reverse_step]
  apply (euclidean_le (Y (j+1) - rotInv (β • Y j))).trans
  exact (mul_le_mul_of_nonneg_left (hs j hj) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- The weak clock estimate in the original chart. The factor two from
the norm comparison occurs once for the sum of all step errors. -/
theorem weak_Y_chart (hb : 0 < β) (he : 0 ≤ ε) (hr : ∑ j ∈ Finset.range n, x j ≤ R)
    (hs : ∀ j < n, ‖Y (j+1) - rotInv (β • Y j)‖ ≤ ε*β^j*x j) :
    ‖(((-β)^n)⁻¹) • ((fun w : Clock => -rot w)^[n] (Y n)) - Y 0‖ ≤ (2*ε)/β * R := by
  have h := Passage.weak_Y turn (fun i => zRead (Y i)) hb (by positivity : 0 ≤ 2*ε)
    hr (lift_step Y hs)
  rw [undo_power] at h
  exact (sup_le _).trans h

/-- A passage with entrance near e, measured against the nominal phase.
The right side is independent of the number of steps. -/
theorem weak_Y_phase (hb : 0 < β) (he : 0 ≤ ε) (hr : ∑ j ∈ Finset.range n, x j ≤ R)
    (h₀ : ‖Y 0 - e‖ ≤ η)
    (hs : ∀ j < n, ‖Y (j+1) - rotInv (β • Y j)‖ ≤ ε*β^j*x j) :
    ‖(((-β)^n)⁻¹) • Y n - (System.angles (n • (phase : Rotation.Direction))).val‖ ≤
      (2*ε)/β * R + 2*η := by
  have h := Passage.stable_clock turn (fun i => zRead (Y i)) hb (by positivity : 0 ≤ 2*ε)
    (lift_step Y hs)
  have hz : (-β)^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hb.ne')
  have ha (v : Concrete.Z) : ((-β)^n)⁻¹ • zRead (Y n) - v =
      ((-β)^n)⁻¹ • (zRead (Y n) - (-β)^n • v) := by rw [smul_sub,inv_smul_smul₀ hz]
  apply (sup_le _).trans
  change ‖((-β)^n)⁻¹ • zRead (Y n) -
    zRead (System.angles (n • (phase : Rotation.Direction))).val‖ ≤ _
  rw [← phase_power]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (turn^[n] (zRead (Y 0))) _).trans
    (add_le_add ?_ ?_)
  · rw [ha,norm_smul,Real.norm_eq_abs,abs_inv,abs_pow,abs_neg,abs_of_pos hb,
      inv_mul_le_iff₀ (by positivity : 0 < β^n),← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  · rw [← dist_eq_norm,turn_power_dist,dist_eq_norm]
    exact (euclidean_le (Y 0 - e)).trans (mul_le_mul_of_nonneg_left h₀ (by norm_num))

#print axioms no_sup_isometry
#print axioms no_sup_bound
#print axioms invQ_step
#print axioms invQ_power
#print axioms phase_power
#print axioms weak_Y_chart
#print axioms weak_Y_phase
end Closing.EuclideanClock
