module

public import ClosingVerification.ExponentUniform
public import ClosingVerification.ExponentAmbient

@[expose] public section
/-! Changing to a chart based a fixed number of iterates earlier
preserves the two expansion ranks and the two-sided zero line. -/
noncomputable section
open Function Filter Set
open scoped Topology
namespace Closing.Fold.Exponent
open Global Local Local.Escape Angular
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false

def lengths (e : Ends → M) (g : Global.Diff) (z v : Ends) (n : ℕ) :=
  ‖fderiv ℝ (embed ∘ g^[n] ∘ e) z v‖

def Signature (e : Ends → M) (g : Global.Diff) (z : Ends) : Prop :=
  ExpansionRank (lengths e g z) 14 ∧ ExpansionRank (lengths e (reverseDiff g) z) 13 ∧
    ∃ v : Ends, v ≠ 0 ∧ ∀ w, (ZeroRate (lengths e g z w) ∧
      ZeroRate (lengths e (reverseDiff g) z w)) ↔ w ≠ 0 ∧ ∃ a : ℝ, w = a • v

private theorem change_expands {w w' : Ends → ℕ → ℝ} {U : Submodule ℝ Ends} {C : ℝ}
    (hC : 0 < C) (h : ∀ v n, w v n ≤ C * w' v n) (hw : ExpandsOn w U) :
    ExpandsOn w' U := by
  obtain ⟨q,hq,hq'⟩ := hw
  obtain ⟨a,ha,ha'⟩ := exists_between hq
  have ha0 := zero_lt_one.trans ha
  have hr : 1 < q / a := (one_lt_div ha0).mpr ha'
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt C hr
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop N,hq'] with n hn hn' v hv
  have he := hN.trans_le (pow_le_pow_right₀ hr.le hn)
  rw [div_pow,lt_div_iff₀ (pow_pos ha0 n)] at he
  apply le_of_mul_le_mul_left _ hC
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right he.le (norm_nonneg v)).trans
    ((hn' v hv).trans (h v n))

private theorem change_rank {w w' : Ends → ℕ → ℝ} {d : ℕ} {C : ℝ}
    (hC : 0 < C) (h : ∀ v n, Within C (w v n) (w' v n)) (hw : ExpansionRank w d) :
    ExpansionRank w' d := by
  obtain ⟨⟨U,hU,hUd⟩,h'⟩ := hw
  exact ⟨⟨U,change_expands hC (fun v n => (h v n).1) hU,hUd⟩,
    fun V hV => h' V (change_expands hC (fun v n => (h v n).2) hV)⟩

private theorem change_zero {w w' : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (h : ∀ n, Within C (w n) (w' n)) (hw : ZeroRate w) :
    ZeroRate w' := by
  have hl (n : ℕ) : C⁻¹ * w n ≤ w' n := (inv_mul_le_iff₀ hC).mpr (h n).1
  have hp (n : ℕ) : 0 < w' n := (mul_pos (inv_pos.mpr hC) (hw.1 n)).trans_le (hl n)
  refine ⟨hp,tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hw.scale (inv_pos.mpr hC)).2 (hw.scale hC).2 ?_ ?_⟩
  · exact fun n => div_le_div_of_nonneg_right (Real.log_le_log
      (mul_pos (inv_pos.mpr hC) (hw.1 _)) (hl n)) (Nat.cast_nonneg _)
  · exact fun n => div_le_div_of_nonneg_right (Real.log_le_log
      (hp n) (h n).2) (Nat.cast_nonneg _)

private theorem change_zero_iff {w w' : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (h : ∀ n, Within C (w n) (w' n)) :
    ZeroRate w' ↔ ZeroRate w :=
  ⟨change_zero hC (fun n => (h n).symm),change_zero hC h⟩

private theorem compare_steps {C : ℝ} {w : ℕ → ℝ} (hC : 1 ≤ C)
    (hw : ∀ n, 0 ≤ w n) (h : ∀ n, Within C (w n) (w (n+1))) (n j : ℕ) :
    Within (C^j) (w n) (w (n+j)) := by
  induction j with
  | zero => exact Within.self (by simp) (hw _)
  | succ j ih =>
    rw [pow_succ,← Nat.add_assoc]
    exact ih.trans (h _) (pow_nonneg (zero_le_one.trans hC) _) (zero_le_one.trans hC)

variable {r : Rates} {ρ t : ℝ} {g : Global.Diff} {z : Ends}

private theorem reverse_lengths (e : Ends → M) (v : Ends) (n j : ℕ) :
    lengths ((reverseDiff g)^[j] ∘ e) (reverseDiff g) z v n =
      lengths e (reverseDiff g) z v (n+j) := by
  rw [lengths,lengths,iterate_add]
  rfl

private theorem forward_lengths (e : Ends → M) (v : Ends) {n j : ℕ} (h : j ≤ n) :
    lengths ((reverseDiff g)^[j] ∘ e) g z v n =
      lengths e g z v (n-j) := by
  have he : g^[n] ∘ (reverseDiff g)^[j] ∘ e = g^[n-j] ∘ e := by
    funext x
    have hs := (show LeftInverse g (reverseDiff g) from g.homeo.apply_symm_apply).iterate j (e x)
    simp only [comp_apply]
    conv_lhs => rw [← Nat.sub_add_cancel h,iterate_add_apply,hs]
  rw [lengths,lengths,he]

private theorem early_lengths (e : Ends → M) (v : Ends) {n j : ℕ} (h : n ≤ j) :
    lengths ((reverseDiff g)^[j] ∘ e) g z v n =
      lengths e (reverseDiff g) z v (j-n) := by
  have he : g^[n] ∘ (reverseDiff g)^[j] ∘ e = (reverseDiff g)^[j-n] ∘ e := by
    funext x
    have hs := (show LeftInverse g (reverseDiff g) from g.homeo.apply_symm_apply).iterate n
    simp only [comp_apply]
    conv_lhs => rw [← Nat.add_sub_of_le h,iterate_add_apply,hs]
  rw [lengths,lengths,he]

variable [des : Closing.Design] [fig : Closing.OvalData]
include des fig in
/-- The identity after cancellation of the first j steps yields a
uniform comparison by a factor bounded by C^j, including n < j. -/
theorem Signature.shift (h : Signature (encode r ρ t) g z)
    (_hρ : ρ ≠ 0) (_ht : t ≠ 0) (j : ℕ) :
    Signature ((reverseDiff g)^[j] ∘ encode r ρ t) g z := by
  let e := encode r ρ t
  let e' := (reverseDiff g)^[j] ∘ e
  obtain ⟨A,hA,h₁⟩ := ambient_step_uniform (r := r) (ρ := ρ) (t := t) g
  obtain ⟨D,hD,h₂⟩ := ambient_step_uniform (r := r) (ρ := ρ) (t := t) (reverseDiff g)
  let C := max A D
  have hC : 1 ≤ C := hA.trans (le_max_left _ _)
  have hC' := zero_lt_one.trans_le hC
  have hF (v : Ends) (n k : ℕ) :
      Within (C^k) (lengths e g z v n) (lengths e g z v (n+k)) :=
    compare_steps hC (fun _ => norm_nonneg _) (fun i =>
      (h₁ z v i).mono (norm_nonneg _) (norm_nonneg _) (le_max_left _ _)) n k
  have hR (v : Ends) (n k : ℕ) :
      Within (C^k) (lengths e (reverseDiff g) z v n)
        (lengths e (reverseDiff g) z v (n+k)) :=
    compare_steps hC (fun _ => norm_nonneg _) (fun i =>
      (h₂ z v i).mono (norm_nonneg _) (norm_nonneg _) (le_max_right _ _)) n k
  have hf (v : Ends) (n : ℕ) : Within (C^j) (lengths e g z v n) (lengths e' g z v n) := by
    rcases le_total j n with h|h
    · rw [show lengths e' g z v n = _ from forward_lengths e v h]
      simpa only [Nat.sub_add_cancel h] using (hF v (n-j) j).symm
    · rw [show lengths e' g z v n = _ from early_lengths e v h]
      have H : Within (C^n) (lengths e g z v n) (lengths e (reverseDiff g) z v 0) := by
        simpa only [Nat.zero_add,lengths,Function.iterate_zero] using (hF v 0 n).symm
      have h' := H.trans (hR v 0 (j-n)) (by positivity) (by positivity)
      rwa [← pow_add,Nat.add_sub_of_le h,Nat.zero_add] at h'
  have hr (v : Ends) (n : ℕ) :
      Within (C^j) (lengths e (reverseDiff g) z v n) (lengths e' (reverseDiff g) z v n) := by
    rw [show lengths e' (reverseDiff g) z v n = _ from reverse_lengths e v n j]
    exact hR v n j
  have hp := pow_pos hC' j
  obtain ⟨h₃,h₄,v,hv,hv'⟩ := h
  refine ⟨change_rank hp hf h₃,change_rank hp hr h₄,v,hv,fun w => ?_⟩
  exact ((change_zero_iff hp (hf w)).and (change_zero_iff hp (hr w))).trans (hv' w)

#print axioms Signature.shift
end Closing.Fold.Exponent

