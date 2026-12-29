module

public import ClosingVerification.FiberLinear

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-!
Why the strong stable estimate uses moving coordinates.

In the actual local chart of Section 3, translate the P saddle in the
fixed subspace of the reflection on l. The resulting smooth map has the
same derivatives as P. For arbitrarily long bounded P segments, even with
l initially zero, its raw l-coordinate need not decay. Recentering restores
exact decay. This is a local example. It does not assert the existence of
a full visit or periodic orbit and does not contradict the estimate in the
straightened coordinates of Section 4.
-/
noncomputable section
open Filter Topology
open scoped Manifold ContDiff
namespace Closing.Local.TranslatedSaddle
open Angular

variable (s : Rates)

/-- A vector in the strong stable space left fixed by J₀. -/
def offset (δ : ℝ) : Y := cons 0 (fun _ => δ)

theorem offset_norm {δ : ℝ} (h : 0 ≤ δ) : ‖offset δ‖ = δ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg h).mpr
    intro i
    cases i using Fin.cases with
    | zero => simpa [offset] using h
    | succ i => simp [offset,Real.norm_eq_abs,abs_of_nonneg h]
  · simpa only [offset,cons_succ,Real.norm_eq_abs,abs_of_nonneg h] using
      norm_le_pi_norm (offset δ) (Fin.succ (0 : Fin 11))

theorem flip_offset (δ : ℝ) : flip (offset δ) = offset δ := by
  simp [flip,offset]

theorem flip_sub {n : ℕ} (x y : Fin (n+1) → ℝ) :
    flip (x-y) = flip x - flip y := by
  funext i
  cases i using Fin.cases with
  | zero => simp [flip,sub_eq_add_neg,add_comm]
  | succ i => simp [flip,tail]

theorem flip_smul {n : ℕ} (a : ℝ) (x : Fin (n+1) → ℝ) :
    flip (a • x) = a • flip x := by
  funext i
  cases i using Fin.cases with
  | zero => simp [flip]
  | succ i => simp [flip,tail]

def translation (c : Y) : Model ≃ₘ[ℝ] Model := by
  refine ⟨⟨fun x => x + (0,c), fun x => x - (0,c), ?_, ?_⟩,
    contMDiff_iff_contDiff.mpr ?_, contMDiff_iff_contDiff.mpr ?_⟩
  · intro x; exact add_sub_cancel_right x _
  · intro x; exact sub_add_cancel x _
  · change ContDiff ℝ ∞ (fun x : Model => x + (0,c))
    fun_prop
  · change ContDiff ℝ ∞ (fun x : Model => x - (0,c))
    fun_prop

/-- Translation by c after P and by -c before P. -/
def shifted (δ : ℝ) : Model ≃ₘ[ℝ] Model :=
  let T := translation (offset δ)
  (T.symm.trans s.pMap).trans T

theorem conjugacy (δ : ℝ) (x : Model) :
    shifted s δ (x + (0,offset δ)) = s.P x + (0,offset δ) := by
  change s.P (x + (0,offset δ) - (0,offset δ)) + (0,offset δ) = _
  rw [add_sub_cancel_right]

theorem shifted_apply (δ : ℝ) (x : Model) :
    shifted s δ x = s.P x + (0,(1-s.lam) • offset δ) := by
  have h := conjugacy s δ (x - (0,offset δ))
  rw [sub_add_cancel] at h
  rw [h]
  apply Prod.ext
  · simp [Rates.P]
  · simp only [Rates.P,Prod.snd_add,Prod.snd_sub,flip_sub,flip_offset,smul_sub,sub_smul,one_smul]
    abel

theorem jets (δ : ℝ) :
    fderiv ℝ (shifted s δ) = fderiv ℝ s.P ∧
      fderiv ℝ (fderiv ℝ (shifted s δ)) = fderiv ℝ (fderiv ℝ s.P) := by
  have h : fderiv ℝ (shifted s δ) = fderiv ℝ s.P := by
    rw [show ⇑(shifted s δ) = fun x => s.P x + (0,(1-s.lam) • offset δ) from
      funext (shifted_apply s δ)]
    funext x
    exact fderiv_add_const _
  exact ⟨h,by rw [h]⟩

theorem centered_step (δ : ℝ) (x : Model) :
    ‖(shifted s δ x).2 - offset δ‖ = s.lam * ‖x.2 - offset δ‖ := by
  have h := conjugacy s δ (x - (0,offset δ))
  rw [sub_add_cancel] at h
  rw [h,Prod.snd_add,add_sub_cancel_right]
  change ‖s.lam • flip (x.2 - offset δ)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos s.hl, Escape.flip_norm]

def path (δ : ℝ) (n i : ℕ) : Model :=
  (((-s.b)^i, ((-s.σ)^(n-i) * 16) • e, 0, 0), (1-s.lam^i) • offset δ)

theorem flip_e : flip e = -e := by
  funext i
  fin_cases i
  · rfl
  · exact (show -(0 : ℝ) = 0 from neg_zero).symm

theorem path_step (δ : ℝ) {n i : ℕ} (hi : i < n) :
    path s δ n (i+1) = shifted s δ (path s δ n i) := by
  rw [shifted_apply]
  apply Prod.ext
  · simp only [Prod.fst_add, add_zero, Rates.P, path, Prod.mk.injEq,
      mul_zero,smul_zero,flip_smul,flip_e,smul_neg,smul_smul]
    have hp : (-s.σ)^(n-i) = (-s.σ)^(n-(i+1)) * (-s.σ) := by
      rw [← pow_succ, show n-(i+1)+1 = n-i by omega]
    rw [hp, pow_succ', ← neg_smul]
    have hs := s.hσ.ne'
    simp only [true_and,and_true]
    congr 1
    field_simp
  · simp only [Prod.snd_add, Rates.P,path,flip_smul,flip_offset,smul_smul,
      ← add_smul]
    congr 1
    rw [pow_succ]
    ring

theorem e_norm : ‖e‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  fin_cases i <;> simp [e]

theorem path_bound (hb : s.b ≤ 1) (hσ : s.σ ≤ 1) (hl : s.lam ≤ 1)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (n i : ℕ) : ‖path s δ n i‖ ≤ 16 := by
  have h₁ : s.b^i ≤ 1 := pow_le_one₀ s.hb.le hb
  have h₂ : s.σ^(n-i) ≤ 1 := pow_le_one₀ s.hσ.le hσ
  have h₃ : s.lam^i ≤ 1 := pow_le_one₀ s.hl.le hl
  have h₄ := pow_nonneg s.hl.le i
  have hz : ‖((-s.σ)^(n-i) * 16) • e‖ ≤ 16 := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_of_pos s.hσ,
      abs_of_pos (by norm_num : (0:ℝ) < 16)]
    exact (mul_le_of_le_one_right (by have := s.hσ; positivity) e_norm).trans (by linarith)
  have ht : ‖(1-s.lam^i) • offset δ‖ ≤ 16 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h₃),offset_norm hd]
    nlinarith
  simp only [path,Prod.norm_def,max_le_iff,norm_zero,Real.norm_eq_abs,
    abs_pow,abs_neg,abs_of_pos s.hb]
  exact ⟨⟨by linarith,hz,by norm_num,by norm_num⟩,ht⟩

theorem centered_path (δ : ℝ) (n i : ℕ) :
    ‖(path s δ n i).2 - offset δ‖ = s.lam^i * ‖offset δ‖ := by
  change ‖(1-s.lam^i) • offset δ - offset δ‖ = _
  rw [sub_smul,one_smul,sub_right_comm,sub_self,zero_sub,norm_neg,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg s.hl.le i)]

/-- For every positive tolerance one fixed local diffeomorphism works
for all D and all geometric rates Λ in [0,1). The segments start at the
mark clock y = 1 with l = 0 and end at the switch clock z = 16e. -/
theorem raw_tail_counterexample (hb : s.b ≤ 1) (hσ : s.σ ≤ 1) (hl : s.lam < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      (∀ x, ‖shifted s δ x - s.P x‖ < ε) ∧
      fderiv ℝ (shifted s δ) = fderiv ℝ s.P ∧
      fderiv ℝ (fderiv ℝ (shifted s δ)) = fderiv ℝ (fderiv ℝ s.P) ∧
      (∀ x, shifted s δ (x + (0,offset δ)) = s.P x + (0,offset δ)) ∧
      ∀ D Λ : ℝ, 0 ≤ Λ → Λ < 1 → ∀ᶠ n : ℕ in atTop,
        ∃ w : ℕ → Model, (w 0).1.1 = 1 ∧ (w 0).2 = 0 ∧
          (w n).1.2.1 = (16:ℝ) • e ∧
          (∀ i < n, w (i+1) = shifted s δ (w i)) ∧
          (∀ i ≤ n, ‖w i‖ ≤ 16 ∧
            ‖(w i).2 - offset δ‖ = s.lam^i * ‖offset δ‖) ∧
          D * Λ^n < ‖(w n).2‖ := by
  obtain ⟨δ,hd,hd'⟩ := exists_between (lt_min hε zero_lt_one)
  obtain ⟨hδε,hd1⟩ := lt_min_iff.mp hd'
  refine ⟨δ,hd,hδε,?_,(jets s δ).1,(jets s δ).2,conjugacy s δ,?_⟩
  · intro x
    rw [shifted_apply,add_sub_cancel_left,Prod.norm_def,norm_zero,max_eq_right
      (norm_nonneg _),norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hl),
      offset_norm hd.le]
    nlinarith [s.hl]
  intro D Λ hΛ hΛ'
  have ht : Tendsto (fun n : ℕ => D * Λ^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hΛ hΛ').const_mul D
  have ht' : Tendsto (fun n : ℕ => (1-s.lam^n)*δ) atTop (𝓝 δ) := by
    simpa only [sub_zero,one_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one s.hl.le hl).const_sub 1).mul_const δ
  filter_upwards [ht.eventually_lt ht' hd] with n hn
  refine ⟨path s δ n,by simp [path],by simp [path],by simp [path],
    fun _ hi => path_step s δ hi,fun i _ => ⟨path_bound s hb hσ hl.le hd.le hd1.le n i,
      centered_path s δ n i⟩,?_⟩
  change D * Λ^n < ‖(1-s.lam^n) • offset δ‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (sub_nonneg.mpr (pow_le_one₀ s.hl.le hl.le)),offset_norm hd.le]
  exact hn

#print axioms raw_tail_counterexample
end Closing.Local.TranslatedSaddle
