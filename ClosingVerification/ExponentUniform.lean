module

public import ClosingVerification.ExponentRates

@[expose] public section
/-! Maximal dimensions of subspaces with uniformly positive lower
logarithmic growth. The comparison applies in either time direction. -/
noncomputable section
namespace Closing.Fold.Exponent
open Filter Set
set_option maxHeartbeats 1000000

def ExpandsOn (w : Ends → ℕ → ℝ) (U : Submodule ℝ Ends) : Prop :=
  ∃ q : ℝ, 1 < q ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ U, q^n * ‖v‖ ≤ w v n

def ExpansionRank (w : Ends → ℕ → ℝ) (d : ℕ) : Prop :=
  (∃ U, ExpandsOn w U ∧ Module.finrank ℝ U = d) ∧
  ∀ U, ExpandsOn w U → Module.finrank ℝ U ≤ d

private theorem absorb_constants {q C : ℝ} (hq : 1 < q) (hc : 0 ≤ C) (D : ℝ) :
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


theorem to_all_times {P : ℕ → Prop} {w : Ends → ℕ → ℝ} {U : Submodule ℝ Ends}
    {C D q : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 1 < q)
    (hw : ∀ v n, 0 ≤ w v n) (hstep : ∀ v n, w v (n+1) ≤ C * w v n)
    (hP : Nonlacunary P)
    (hmark : ∀ᶠ n : ℕ in atTop, P n → ∀ v ∈ U, q^n * ‖v‖ ≤ D * w v n) :
    ExpandsOn w U := by
  obtain ⟨a,ε,ha,hε,h⟩ := absorb_constants hq hC D
  obtain ⟨N,hN⟩ := eventually_atTop.mp hmark
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop N,h,hP ε hε] with n hn h' hk v hv
  obtain ⟨k,hkn,hk',hk⟩ := hk
  have he : w v k ≤ C^(k-n)*w v n := by
    clear hk hk'
    induction k,hkn using Nat.le_induction with
    | base => simp
    | succ k hnk ih =>
      rw [Nat.succ_sub hnk,pow_succ',mul_assoc]
      exact (hstep v k).trans (mul_le_mul_of_nonneg_left ih hC)
  have hm := (hN k (hn.trans hkn) hk v hv).trans (mul_le_mul_of_nonneg_left he hD)
  have ht : 0 < D * C^(k-n) ∨ v = 0 := by
    by_cases hz : v = 0
    · exact Or.inr hz
    left
    have hpos : 0 < q^k * ‖v‖ :=
      mul_pos (pow_pos (zero_lt_one.trans hq) _) (norm_pos_iff.mpr hz)
    rw [← mul_assoc] at hm
    exact lt_of_le_of_ne (by positivity) (fun h0 => by rw [←h0,zero_mul] at hm; exact hpos.not_ge hm)
  rcases ht with ht|rfl
  · apply le_of_mul_le_mul_left _ ht
    rw [← mul_assoc,mul_comm (D * _),mul_assoc D]
    exact (mul_le_mul_of_nonneg_right (h' k hkn hk') (norm_nonneg v)).trans hm
  · rw [norm_zero,mul_zero]
    exact hw _ _

theorem to_returns {P : ℕ → Prop} {w : Ends → ℕ → ℝ} {U : Submodule ℝ Ends}
    {D : ℝ} {L : ℕ → Ends →L[ℝ] Ends} (hD : 0 < D) (hw : ExpandsOn w U)
    (hmark : ∀ n, P n → ∀ v, w v n ≤ D * ‖L n v‖) :
    ∃ q : ℝ, 1 < q ∧ ∀ᶠ n : ℕ in atTop, P n → ∀ v ∈ U, q^n * ‖v‖ ≤ ‖L n v‖ := by
  obtain ⟨q,hq,h⟩ := hw
  obtain ⟨a,ε,ha,hε,h'⟩ := absorb_constants hq (le_refl (0:ℝ)) D
  refine ⟨a,ha,?_⟩
  filter_upwards [h,h'] with n hn he hp v hv
  have h1 := he n le_rfl (le_add_of_nonneg_right (by positivity))
  rw [Nat.sub_self,pow_zero,mul_one] at h1
  apply le_of_mul_le_mul_left _ hD
  rw [← mul_assoc,mul_comm D]
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ((hn v hv).trans (hmark _ hp _))

#print axioms to_all_times
end Closing.Fold.Exponent

