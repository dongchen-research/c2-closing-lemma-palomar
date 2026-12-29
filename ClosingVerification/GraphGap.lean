module

public import ClosingVerification.GraphJets

@[expose] public section
/-! The C² growth graph from two ordinary one-step contraction gaps.
No hypotheses about unknown derivatives of the trajectory are needed. -/
noncomputable section
namespace Closing.Saddle.Gap
open Local ContinuousLinearMap
open scoped NNReal
set_option maxHeartbeats 1100000
variable {S U E : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]
    [NormedAddCommGroup E] [NormedSpace ℝ S] [NormedSpace ℝ U] [NormedSpace ℝ E]
    {s v M R : ℝ} {K K' L : ℝ≥0} {g : S × U → S} {h : (S × U) × U → U}

omit [NormedSpace ℝ E] in
theorem three_bound (hs : 0 < s) (hM : 1 ≤ M) (h₁ : s ≤ M) (h₂ : 1 ≤ s*M)
    (hR : 0 ≤ R) {x : E} {X : ℕ → E} (hx : ‖x‖ ≤ R)
    (hX : ∀ j, ‖X j‖ ≤ s^j*R) (i : ℕ) : ‖three x X i‖ ≤ M*s^i*R := by
  simp only [three,Prod.norm_def,max_le_iff]
  refine ⟨?_,(hX i).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) hM) hR),(hX (i+1)).trans ?_⟩
  · cases i with
    | zero => simpa using hx.trans (le_mul_of_one_le_left hR hM)
    | succ j =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      apply (hX j).trans
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        ((le_mul_of_one_le_right (by positivity : 0 ≤ s^j) h₂).trans_eq (by ring)) hR
  · rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity)) hR

variable [CompleteSpace S] [CompleteSpace U] (a : Gap s K g h)

theorem point_bound (hM : 1 ≤ M) (h₁ : s ≤ M) (h₂ : 1 ≤ s*M)
    (p t : S) (i : ℕ) :
    ‖three (t,0) (a.path t) i - three (p,0) (a.path p) i‖ ≤ M*s^i*‖t-p‖ := by
  have he : three (t,0) (a.path t) i - three (p,0) (a.path p) i =
      three (t-p,0) (fun j => a.path t j - a.path p j) i := by
    by_cases hi : i = 0 <;> simp [three,hi,Prod.mk_sub_mk]
  rw [he]
  apply three_bound a.pos hM h₁ h₂ (norm_nonneg _)
  · simp [Prod.norm_def]
  · intro j; simpa using a.path_lip p t j

omit [CompleteSpace S] [CompleteSpace U] in
theorem lin_bound (hs : 0 < s) (hM : 1 ≤ M) (h₁ : s ≤ M) (h₂ : 1 ≤ s*M)
    (Z : ℕ → Lin S (S × U)) (hz : ∀ j, ‖Z j‖ ≤ s^j*1) (i : ℕ) :
    ‖join3 (tripleV Z i)‖ ≤ M*s^i := by
  have hb : ‖initV (S := S) (U := U)‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro t
    simp [initV,Prod.norm_def]
  have he : ‖join3 (tripleV Z i)‖ = ‖tripleV Z i‖ := by
    simp only [join3,opNorm_prod,Prod.norm_def]
  rw [he]
  simpa only [mul_one,tripleV] using three_bound hs hM h₁ h₂ zero_le_one hb hz i

theorem one_bound (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (p : S) (Z : ℕ → Lin S (S × U)) (hz : ∀ j, ‖Z j‖ ≤ s^j*1) (i : ℕ) :
    ‖a.firstJet p Z i‖ ≤ s^i * 1 := by
  refine preserve_bound a.estimate zero_le_one (a.firstJet_deriv hg hh) ?_ p Z hz i
  intro z t Y hy j
  have hs := a.pos
  have hj := a.estimate.small t Y (a.path z) j (1*‖t-z‖) (by positivity) (fun k _ => hy k)
  have he := hj.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
      (show (K : ℝ) ≤ 1 from a.lt.le)) (by positivity : 0 ≤ s^j))
  cases j with
  | zero =>
    simp only [recurrence,sStep,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,pow_zero,
        one_mul,max_le_iff] at he ⊢
    exact ⟨le_rfl,he.2⟩
  | succ j => exact he

theorem jet_variation (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (b : Gap v K' g h)
    (hv : s^2 ≤ v) (hM : 1 ≤ M) (h₁ : s ≤ M) (h₂ : 1 ≤ s*M)
    (lip : ∀ i, LipschitzWith L (fderiv ℝ (row g h i)))
    {D : ℝ} (hd : 0 ≤ D) (cost : (K':ℝ)*D + L*M^2 ≤ D)
    (p t : S) (Z Y : ℕ → Lin S (S × U)) (hz : ∀ i, ‖Z i‖ ≤ s^i * 1)
    (hy : ∀ i, ‖Y i - Z i‖ ≤ v^i * (D * ‖t-p‖)) (i : ℕ) :
    ‖a.firstJet t Y i - a.firstJet p Z i‖ ≤ v^i * (D * ‖t-p‖) := by
  have hs := a.pos
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hk := (b.estimate.linearized a.path (a.firstJet_deriv hg hh)).small t Y Z i
    _ (mul_nonneg hd (norm_nonneg _)) (fun j _ => hy j)
  have step : ‖a.firstJet t Z i - a.firstJet p Z i‖ ≤ v^i * (L*M^2 * ‖t-p‖) := by
    unfold firstJet jet
    rw [← sub_comp]
    refine (opNorm_comp_le _ _).trans ?_
    have hl := ((lip i).norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left
      (a.point_bound hM h₁ h₂ p t i) L.coe_nonneg)
    refine (mul_le_mul hl (lin_bound hs hM h₁ h₂ Z hz i) (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ = (s^2)^i * (L*M^2 * ‖t-p‖) := by rw [← pow_mul,mul_comm 2 i,pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hv _) (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a.firstJet t Z i) _).trans
    ((add_le_add hk step).trans ?_)
  rw [← mul_add, ← mul_assoc (K':ℝ), ← add_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cost (norm_nonneg _))
    (pow_nonneg b.pos.le _)

theorem smooth_of_rows (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (b : Gap v K' g h) (hv : s ≤ v) (hv' : s^2 ≤ v)
    (lip : ∀ i, LipschitzWith L (fderiv ℝ (row g h i))) :
    ContDiff ℝ 2 a.graph ∧
    ∀ x, ‖fderiv ℝ (fderiv ℝ a.graph) x‖ ≤
      L*(max 1 (max s s⁻¹))^2 / (1 - (K':ℝ)) := by
  let M := max 1 (max s s⁻¹)
  have h₁ : s ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 1 ≤ s*M := by
    have hc : s⁻¹ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    simpa [a.pos.ne'] using mul_le_mul_of_nonneg_left hc a.pos.le
  have hk : 0 < 1 - (K':ℝ) := sub_pos.mpr b.lt
  let D := L*M^2 / (1 - (K':ℝ))
  have hd : 0 ≤ D := div_nonneg (mul_nonneg L.coe_nonneg (sq_nonneg _)) hk.le
  have cost : (K':ℝ)*D + L*M^2 ≤ D := by
    have he : D * (1-(K':ℝ)) = L * M^2 := div_mul_cancel₀ _ hk.ne'
    linarith only [he]
  have he := a.smooth_graph_control (J := a.firstJet) (L := a.secondJet)
    (fun i => pow_le_pow_left₀ a.pos.le hv i) hd b.estimate
    (a.one_bound hg hh) (a.jet_variation hg hh b hv' (le_max_left _ _) h₁ h₂ lip hd cost)
    (a.firstJet_deriv hg hh) (a.secondJet_deriv hg hh) (a.secondJet_cont hg hh)

  exact ⟨he.1,fun x => by simpa only [pow_zero,one_mul] using he.2 x⟩

#print axioms smooth_of_rows
end Closing.Saddle.Gap
