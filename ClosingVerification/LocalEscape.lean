module

public import ClosingVerification.LocalCone
public import ClosingVerification.LocalCutoff

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Uniform escape through the interpolation region of the switch.
The weight need only be in the unit interval. The same proof therefore
applies to all smooth profiles with the given endpoint values. -/
noncomputable section
open Set
namespace Closing.Local
open Global Angular

private theorem projected {F J : Y} {q w : ℝ} (hq : 0 ≤ q)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    w * ‖J‖ + (1-w) * (q*‖J‖) ≤
      ‖w • F + (1-w) • (q • J)‖ + ‖F-J‖ := by
  have hn : 0 ≤ 1-w := sub_nonneg.mpr hw'
  have he : (w+(1-w)*q) • J =
      w • F + (1-w) • (q • J) - w • (F-J) := by
    rw [add_smul,mul_smul,smul_sub]
    abel
  have hh := (norm_sub_le (w • F + (1-w) • (q • J)) (w • (F-J))).trans
    (add_le_add le_rfl (show ‖w • (F-J)‖ ≤ ‖F-J‖ by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw]
      exact mul_le_of_le_one_left (norm_nonneg _) hw'))
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),add_mul,mul_assoc] at hh
  exact hh

theorem cone_escape {c C M : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hM : 1 ≤ M) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ t n D w : ℝ, R ≤ t → 0 < n → n ≤ M*t → R ≤ D →
      0 ≤ w → w ≤ 1 → ∀ F J : Y, c*t^2 ≤ ‖J‖ → ‖F-J‖ ≤ C*(1+t) →
      4*t ≤ ‖w • F + (1-w) • ((D/n) • J)‖ := by
  let L := 4+2*C
  let R := max 1 (L*M/c)
  have hR : 1 ≤ R := le_max_left _ _
  have hl : 0 < L := by unfold L; positivity
  have hm : 0 < M := by linarith
  refine ⟨R,hR,?_⟩
  intro t n D w ht hn hn' hd hw hw' F J hj hf
  have ht' : 0 < t := by linarith
  have hd' : 0 < D := by linarith
  have hu : L*M ≤ t*c := (div_le_iff₀ hc).mp ((le_max_right _ _).trans ht)
  have hv : L*M ≤ D*c := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hd)
  have h1 : L*t ≤ ‖J‖ := by
    have ha : L ≤ t*c := (le_mul_of_one_le_right hl.le hM).trans hu
    linarith [mul_le_mul_of_nonneg_right ha ht'.le]
  have h2 : L*t ≤ D/n*‖J‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hn]
    refine (mul_le_mul_of_nonneg_left hn' (mul_nonneg hl.le ht'.le)).trans ?_
    linarith [mul_le_mul_of_nonneg_right hv (sq_nonneg t),mul_le_mul_of_nonneg_left hj hd'.le]
  have h := (add_le_add (mul_le_mul_of_nonneg_left h1 hw)
    (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hw'))).trans
      (projected (F := F) (div_nonneg hd'.le hn.le) hw hw')
  have h3 := mul_le_mul_of_nonneg_left (hR.trans ht) hC
  unfold L at h
  linarith

theorem cone_norm :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ τ ∈ Icc (0:ℝ) 1, ∀ (t : ℝ) (W l : Y),
      1 ≤ ‖(t,W)‖ → ‖l‖ ≤ 2*‖(t,W)‖ →
      0 < ‖pack (Cutoff.scale τ (1,t,W,l))‖ ∧
      ‖pack (Cutoff.scale τ (1,t,W,l))‖ ≤ M*‖(t,W)‖ := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Block) 2).exists_bound_of_continuousOn
    smooth_pack.continuous.continuousOn
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro τ hτ t W l ht hl
  let T := ‖(t,W)‖
  have hp : 0 < T := zero_lt_one.trans_le ht
  let X := Cutoff.scale τ (1,t,W,l)
  have hx : X ≠ 0 := by
    intro he
    exact one_ne_zero (congrArg Prod.fst he : (1:ℝ) = 0)
  refine ⟨norm_pos_iff.mpr (cone_pack_ne hx),?_⟩
  have hu : ‖X‖ ≤ 2*T := by
    have hz : ‖τ • l‖ ≤ 2*T := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans hl
    change ‖((1:ℝ),t,W,τ • l)‖ ≤ _
    simp only [Prod.norm_def,norm_one,max_le_iff]
    have h₁ : ‖t‖ ≤ T := norm_fst_le (t,W)
    have h₂ : ‖W‖ ≤ T := norm_snd_le (t,W)
    change 1 ≤ T at ht
    exact ⟨by linarith,by linarith,by linarith,hz⟩
  have hv : T⁻¹ • X ∈ Metric.closedBall (0:Block) 2 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm]
    exact hu
  have hb := (hM _ hv).trans (le_max_right 1 M)
  rw [pack_scale,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp,mul_comm] at hb
  exact hb

#print axioms cone_norm
#print axioms cone_escape
end Closing.Local
