module

public import ClosingVerification.SaddleTangent
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! Pointwise control of variations on an infinite orbit. Each one-step
equation uses finitely many neighbors. Iterating a fixed finite number of
times proves convergence at a fixed coordinate from residual convergence
at finitely many coordinates, with no uniform differentiability in i.
The weights can be s^i or max(s,s²)^i. -/
noncomputable section
namespace Closing.Saddle.Local
open Filter Topology Asymptotics

abbrev Operator (P E : Type*) := P → (ℕ → E) → ℕ → E

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {w : ℕ → ℝ} {k : ℝ} {H : Operator P E}

/-- A contraction estimate over the finite set of indices 0 through i+1
suffices at coordinate i. In particular the three nearest coordinates
can be used. -/
structure Estimate (H : Operator P E) (w : ℕ → ℝ) (k : ℝ) : Prop where
  pos : ∀ i, 0 < w i
  nonneg : 0 ≤ k
  lt : k < 1
  small : ∀ p X Y i R, 0 ≤ R →
    (∀ j ≤ i+1, ‖X j - Y j‖ ≤ w j * R) → ‖H p X i - H p Y i‖ ≤ w i * (k * R)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E] in
/-- Pointwise stability of an exact solution X under a comparison Y,
relative to an arbitrary nonnegative scale d. For continuity take d=1.
For derivatives take d(p) equal to the distance to the base point. -/
theorem stability (h : Estimate H w k) {X Y : P → ℕ → E} {d : P → ℝ} {l : Filter P}
    (sol : ∀ p i, X p i = H p (X p) i)
    (hd : ∀ p, 0 ≤ d p) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ p i, ‖X p i - Y p i‖ ≤ w i * (C * d p))
    (res : ∀ i, ∀ e : ℝ, 0 < e → ∀ᶠ p in l, ‖H p (Y p) i - Y p i‖ ≤ e * d p)
    (i : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ p in l, ‖X p i - Y p i‖ ≤ ε * d p := by
  let δ := ε / (2*w i)
  have hδ : 0 < δ := by have := h.pos i; unfold δ; positivity
  have hk := h.nonneg
  have ind (m j : ℕ) :
      ∀ᶠ p in l, ‖X p j - Y p j‖ ≤ w j * ((C*k^m + δ) * d p) := by
    induction m generalizing j with
    | zero =>
      rw [pow_zero,mul_one]
      exact Eventually.of_forall fun p => (bound p j).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hδ.le) (hd p)) (h.pos j).le)
    | succ m ih =>
      have hf : ∀ᶠ p in l, ∀ t ∈ Set.Iic (j+1),
          ‖X p t - Y p t‖ ≤ w t * ((C*k^m + δ) * d p) :=
        (eventually_all_finite (Set.finite_Iic (j+1))).mpr fun t _ => ih t
      have hr : 0 < w j * ((1-k)*δ) := mul_pos (h.pos j) (mul_pos (sub_pos.mpr h.lt) hδ)
      filter_upwards [hf,res j _ hr] with p hp hp'
      have hp0 := hd p
      have H₀ := h.small p (X p) (Y p) j ((C*k^m + δ) * d p) (by positivity) hp
      rw [sol p j]
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        ((add_le_add H₀ hp').trans_eq (by rw [pow_succ]; ring))
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hk h.lt).const_mul C)
  obtain ⟨m,hm⟩ := (ht.eventually (eventually_lt_nhds
    (show C*0 < δ by simpa using hδ))).exists
  have heq : w i * (δ + δ) = ε := by
    have := h.pos i
    unfold δ
    field_simp
    ring
  filter_upwards [ind m i] with p hp
  refine hp.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (add_le_add hm.le le_rfl) (h.pos i).le).trans_eq heq) (hd p)

omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem continuous_coord (h : Estimate H w k) {X : P → ℕ → E}
    (sol : ∀ p i, X p i = H p (X p) i) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ p i, ‖X p i‖ ≤ w i * C)
    (cont : ∀ p i, ContinuousAt (fun t => H t (X p) i) p) (i : ℕ) :
    Continuous (fun p => X p i) := by
  refine continuous_iff_continuousAt.mpr fun p => Metric.tendsto_nhds.mpr fun e he => ?_
  let Y := fun _ : P => X p
  have hb (t : P) (j : ℕ) : ‖X t j - Y t j‖ ≤ w j * ((C+C)*1) :=
    (norm_sub_le _ _).trans ((add_le_add (bound t j) (bound p j)).trans_eq (by ring))
  have hr (j : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ t in 𝓝 p, ‖H t (Y t) j - Y t j‖ ≤ δ * 1 := by
    filter_upwards [Metric.tendsto_nhds.mp (cont p j) δ hδ] with t ht
    change dist (H t (X p) j) (H p (X p) j) < δ at ht
    rw [← sol p j,dist_eq_norm] at ht
    rw [mul_one]
    exact ht.le
  have ht := stability h (d := fun _ => 1) sol (fun _ => zero_le_one)
    (add_nonneg hc hc) hb hr i (e/2) (half_pos he)
  filter_upwards [ht] with t ht'
  rw [dist_eq_norm]
  exact ht'.trans_lt (by simpa using half_lt_self he)

def affine (X : P → ℕ → E) (V : P → ℕ → P →L[ℝ] E) (p t : P) (i : ℕ) :=
  X p i + V p i (t-p)

theorem derivative_coord (h : Estimate H w k) {X : P → ℕ → E} {V : P → ℕ → P →L[ℝ] E}
    (sol : ∀ p i, X p i = H p (X p) i) {C : ℝ} (hc : 0 ≤ C)
    (lip : ∀ p t i, ‖X t i - X p i‖ ≤ w i * C * ‖t-p‖)
    (bound : ∀ p i, ‖V p i‖ ≤ w i * C)
    (lin : ∀ p i, HasFDerivAt (fun t => H t (affine X V p t) i) (V p i) p)
    (p : P) (i : ℕ) : HasFDerivAt (fun t => X t i) (V p i) p := by
  let Y := affine X V p
  have hb (t : P) (j : ℕ) : ‖X t j - Y t j‖ ≤ w j * ((C+C)*‖t-p‖) := by
    unfold Y affine
    rw [← sub_sub]
    exact (norm_sub_le _ _).trans ((add_le_add (lip p t j)
      ((V p j).le_of_opNorm_le (bound p j) _)).trans_eq (by ring))
  have hr (j : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ t in 𝓝 p, ‖H t (Y t) j - Y t j‖ ≤ δ * ‖t-p‖ := by
    have hp : affine X V p p = X p := by funext n; simp [affine]
    filter_upwards [isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp (lin p j)) hδ] with t ht
    simp only [hp,← sol p j] at ht
    unfold Y affine
    rw [← sub_sub]
    exact ht
  refine HasFDerivAt.of_isLittleO (IsLittleO.of_bound ?_)
  intro e he
  filter_upwards [stability h (d := fun t => ‖t-p‖) sol (fun t => norm_nonneg _)
    (add_nonneg hc hc) hb hr i e he] with t ht
  rw [sub_sub]
  exact ht

#print axioms stability
#print axioms derivative_coord
end Closing.Saddle.Local

