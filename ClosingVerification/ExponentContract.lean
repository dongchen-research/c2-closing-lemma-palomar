module

public import ClosingVerification.ExponentShift

@[expose] public section
/-! Contraction at future returns gives contraction at every sufficiently
large time, including from a base point a fixed number of iterates earlier. -/
noncomputable section
open Function Filter Set
namespace Closing.Fold.Exponent
open Global Local Local.Escape Angular
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false

def ContractsOn (w : Ends → ℕ → ℝ) (S : Submodule ℝ Ends) : Prop :=
  ∃ q : ℝ, 1 < q ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ S, q^n * w v n ≤ ‖v‖

private theorem contract_constants {q C : ℝ} (hq : 1 < q) (hc : 0 ≤ C) (D : ℝ) :
    ∃ a ε : ℝ, 1 < a ∧ 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ k → (k : ℝ) ≤ n + ε*n →
        a^n * (D*C^(k-n)) ≤ q^k := by
  obtain ⟨a,ha,hq'⟩ := exists_between hq
  have ha' := zero_lt_one.trans ha
  have hr : 1 < q/a := (one_lt_div ha').mpr hq'
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt C hr
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt D hr
  refine ⟨a,1 / (2*((m:ℝ)+1)),ha,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*N)] with n hn k hk ht
  have ht' : (↑(k-n) : ℝ)* (2*((m:ℝ)+1)) ≤ n := by
    rw [Nat.cast_sub hk]
    rw [one_div,inv_mul_eq_div,← sub_le_iff_le_add',le_div_iff₀ (by positivity)] at ht
    exact ht
  have ht'' : (k-n)*(2*(m+1)) ≤ n := by exact_mod_cast ht'
  have he : N + m*(k-n) ≤ n := by
    have h : 2 * (m * (k-n)) + 2 * (k-n) ≤ n := by convert ht'' using 1; ring
    omega
  have h1 : D * C^(k-n) ≤ (q/a)^n := calc
    _ ≤ (q/a)^N * ((q/a)^m)^(k-n) :=
      mul_le_mul hN.le (pow_le_pow_left₀ hc hm.le _) (by positivity) (by positivity)
    _ = (q/a)^(N + m*(k-n)) := by rw [pow_add,pow_mul]
    _ ≤ _ := pow_le_pow_right₀ hr.le he
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_pos ha' n).le
  rw [div_pow,mul_div_cancel₀ _ (pow_pos ha' n).ne'] at h2
  exact h2.trans (pow_le_pow_right₀ hq.le hk)


private theorem earlier_upper {C : ℝ} {w : ℕ → ℝ} (hC : 0 ≤ C)
    (hs : ∀ n, w n ≤ C * w (n+1)) {m k : ℕ} (h : m ≤ k) :
    w m ≤ C^(k-m) * w k := by
  induction k,h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Nat.succ_sub hk,pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (hs k) (pow_nonneg hC _))

variable [des : Closing.Design] [fig : Closing.OvalData]
variable {r : Rates} {ρ t : ℝ} {g : Global.Diff} {z : Ends}
  {S : Submodule ℝ Ends} {K : Set Ends} {P : ℕ → Prop}

include des fig in
theorem contracts_shift (hρ : ρ ≠ 0) (ht : t ≠ 0) (hK : IsCompact K)
    (hp : Nonlacunary P)
    (hk : ∀ n, P n → g^[n] (encode r ρ t z) ∈ encode r ρ t '' K)
    (hc : ∀ n, P n → ∀ v ∈ S, 2^n * ‖fderiv ℝ (coord r ρ t g n) z v‖ ≤ ‖v‖)
    (j : ℕ) : ContractsOn (lengths ((reverseDiff g)^[j] ∘ encode r ρ t) g z) S := by
  obtain ⟨C,hC,hstep⟩ := ambient_step_uniform (r := r) (ρ := ρ) (t := t) g
  obtain ⟨D,hD,hcomp⟩ := ambient_compare (r := r) hρ ht hK
  have hC' := zero_le_one.trans hC
  obtain ⟨a,ε,ha,hε,he⟩ :=
    contract_constants (by norm_num : (1 : ℝ) < 2) hC' (D * C^j)
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop j,he,hp ε hε] with n hj hn h v hv
  obtain ⟨k,hk₁,hk₂,hP⟩ := h
  have heq : g^[n] ∘ (reverseDiff g)^[j] ∘ encode r ρ t = g^[n-j] ∘ encode r ρ t := by
    funext x
    have hs := (show LeftInverse g (reverseDiff g) from
      g.homeo.apply_symm_apply).iterate j (encode r ρ t x)
    simp only [comp_apply]
    conv_lhs => rw [← Nat.sub_add_cancel hj,iterate_add_apply,hs]
  rw [lengths,heq]
  have hw := earlier_upper hC' (fun i => (hstep z v i).1)
    (show n-j ≤ k by omega)
  have hd := (hcomp g z v k (hk k hP)).2
  rw [show k-(n-j) = j + (k-n) by omega,pow_add] at hw
  have hu := hw.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have hh := mul_le_mul_of_nonneg_left hu (pow_nonneg (zero_le_one.trans ha.le) n)
  have hl := mul_le_mul_of_nonneg_right (hn k hk₁ hk₂)
    (norm_nonneg (fderiv ℝ (coord r ρ t g k) z v))
  exact hh.trans ((le_of_eq (by ring)).trans (hl.trans (hc k hP v hv)))

#print axioms contracts_shift
end Closing.Fold.Exponent

