module

public import ClosingVerification.FamilyBounds

@[expose] public section
/-! Uniform control of the two derivatives in both directions of time.
All constants here are permitted to depend on the fixed linear step. -/
noncomputable section
namespace Closing.Saddle
open Filter Topology
open scoped NNReal
set_option maxHeartbeats 1300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ErrorBound.linear {g : E → E} {ε : ℝ≥0} (h : ErrorBound g ε)
    (A : E →L[ℝ] E) {a : ℝ≥0} (hA : ‖A‖ ≤ a) :
    ErrorBound (A ∘ g) (a * ε) := by
  refine ⟨A.contDiff.comp h.smooth,by simp [h.zero],?_,?_⟩
  · intro x
    exact (size_linear .first x h.smooth A hA).trans
      (mul_le_mul_of_nonneg_left (h.first x) a.coe_nonneg)
  · intro x
    exact (size_linear .second x h.smooth A hA).trans
      (mul_le_mul_of_nonneg_left (h.second x) a.coe_nonneg)

theorem ErrorBound.solution {F : E → E} {k : ℝ≥0} (h : ErrorBound F k)
    (hk : (k : ℝ) ≤ 1/2) (A : E →L[ℝ] E) {a : ℝ≥0} (hA : ‖A‖ ≤ a)
    {u : E → E} (hu : ContDiff ℝ 2 u) (h₀ : u 0 = 0)
    (he : ∀ x, u x = F (u x) + A x) :
    ErrorBound (fun x => u x - A x) (k * (2*a + 2*(2*a)^2)) := by
  have h₁ : u = (F ∘ u) + ⇑A := funext he
  have h₂ : (fun x => u x - A x) = F ∘ u := by
    funext x; exact sub_eq_iff_eq_add.mpr (he x)
  rw [h₂]
  have hb (x : E) (j : Order) :
      size j (F ∘ u) x ≤ k * size j u x + (k:ℝ) * forcing j u x :=
    size_comp j x hu h.smooth h.zero (a := k) h.first h.second
  have hs (x : E) (j : Order) : size j u x ≤ size j (F ∘ u) x + size j A x := by
    calc
      _ = size j ((F ∘ u) + ⇑A) x := congrArg (fun v => size j v x) h₁
      _ ≤ _ := size_add _ _ (h.smooth.comp hu) A.contDiff
  have hd (x : E) : size .first u x ≤ 2*a := by
    have ht := hb x .first
    rw [show forcing .first u x = 0 from rfl,mul_zero,add_zero] at ht
    have hv : size .first A x ≤ a := by simpa only [size,A.fderiv] using hA
    linarith [hs x .first,mul_le_mul_of_nonneg_right hk (size_nonneg .first u x)]
  refine ⟨h.smooth.comp hu,by simp [h₀,h.zero],?_,?_⟩
  · intro x
    have ht := hb x .first
    rw [show forcing .first u x = 0 from rfl,mul_zero,add_zero] at ht
    push_cast
    exact ht.trans (mul_le_mul_of_nonneg_left ((hd x).trans (le_add_of_nonneg_right
      (by positivity))) k.coe_nonneg)
  · intro x
    have hn : size .second A x = 0 := by
      change ‖fderiv ℝ (fderiv ℝ A) x‖ = 0
      rw [show fderiv ℝ A = Function.const E A from funext (fun _ => A.fderiv),fderiv_const]
      exact norm_zero
    have ht := hs x .second
    rw [hn,add_zero] at ht
    have hv : forcing .second u x ≤ (2*(a:ℝ))^2 :=
      pow_le_pow_left₀ (size_nonneg .first u x) (hd x) 2
    have hj := (hb x .second).trans (add_le_add
      (mul_le_mul_of_nonneg_right hk (size_nonneg .second u x))
      (mul_le_mul_of_nonneg_left hv k.coe_nonneg))
    push_cast
    change size .second (F ∘ u) x ≤ _
    linarith [mul_nonneg k.coe_nonneg a.coe_nonneg]

variable [CompleteSpace E]
theorem small_inverse {f : E → E} (T : E ≃L[ℝ] E) {a ε : ℝ≥0}
    (ha : ‖T.symm.toContinuousLinearMap‖ ≤ a)
    (h : ErrorBound (fun x => f x - T x) ε)
    (he : ((a*ε : ℝ≥0) : ℝ) ≤ 1/2) :
    ∃ e : E ≃ E, ⇑e = f ∧
      ErrorBound (fun x => e.symm x - T.symm x) (a*ε * (2*a + 2*(2*a)^2)) := by
  let F := (-T.symm.toContinuousLinearMap) ∘ (fun x => f x - T x)
  have hF : ErrorBound F (a*ε) := h.linear _ (by rw [norm_neg]; exact ha)
  have hl : LipschitzWith (a*ε) F :=
    lipschitzWith_of_nnNorm_fderiv_le (hF.smooth.differentiable (by decide)) hF.first
  obtain ⟨G,hG,hg,_⟩ := inverse_contraction F hF.smooth
    ⟨(show ((a*ε:ℝ≥0):ℝ) < 1 by linarith),hl⟩
  let u : E → E := G ∘ T.symm
  have hi (x y : E) : u y = x ↔ f x = y := by
    rw [show u y = G (T.symm y) from rfl,hg]
    conv_lhs => rw [← T.injective.eq_iff]
    change T x = T (-T.symm (f x - T x) + T.symm y) ↔ f x = y
    rw [map_add,map_neg,T.apply_symm_apply,T.apply_symm_apply]
    constructor
    · intro hx
      have hv : f x = -( -(f x - T x) + y) + (T x + y) := by abel
      rw [← hx] at hv
      rw [hv]; abel
    · intro hx; rw [hx]; abel
  have hz : u 0 = 0 := (hi 0 0).mpr (by simpa using h.zero)
  let e : E ≃ E := ⟨f,u,fun x => (hi _ _).mpr rfl,fun x => (hi _ _).mp rfl⟩
  refine ⟨e,rfl,hF.solution he T.symm.toContinuousLinearMap ha (hG.comp T.symm.contDiff)
    hz (fun x => (hg _ _).mp rfl)⟩

theorem Deviates.invert {P : Type} [TopologicalSpace P] {p : P}
    {f : P → E → E} (T : E ≃L[ℝ] E) (h : Deviates p f T) :
    ∃ e : P → E ≃ E, (∀ᶠ q in 𝓝 p, ⇑(e q) = f q) ∧
      Deviates p (fun q => ⇑(e q)) T ∧ Deviates p (fun q => ⇑(e q).symm) T.symm := by
  obtain ⟨ε,hε,hz,hh⟩ := h
  let a := ‖T.symm.toContinuousLinearMap‖₊
  let δ := fun q => a*ε q * (2*a + 2*(2*a)^2)
  have he : Tendsto (fun q => ((a*ε q : ℝ≥0) : ℝ)) (𝓝 p) (𝓝 0) := by
    simpa using hε.const_mul (a : ℝ)
  have ht : Tendsto (fun q => ((δ q : ℝ≥0) : ℝ)) (𝓝 p) (𝓝 0) := by
    simpa [δ] using he.mul_const (2*(a:ℝ) + 2*(2*(a:ℝ))^2)
  have hw : ∀ᶠ q in 𝓝 p, ∃ e : E ≃ E, ⇑e = f q ∧
      ErrorBound (fun x => e.symm x - T.symm x) (δ q) := by
    filter_upwards [hh,he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with q hq hu
    exact small_inverse T (a := a) le_rfl hq (le_of_lt hu)
  classical
  obtain ⟨W,hW,hw'⟩ := eventually_iff_exists_mem.mp hw
  let e := fun q => if hq : q ∈ W then (hw' q hq).choose else T.toEquiv
  have hr : ∀ᶠ q in 𝓝 p, ⇑(e q) = f q ∧
      ErrorBound (fun x => (e q).symm x - T.symm x) (δ q) := by
    filter_upwards [hW] with q hq
    simp only [e,dite_eq_left hq]
    exact (hw' q hq).choose_spec
  refine ⟨e,hr.mono fun _ hq => hq.1,⟨ε,hε,hz,?_⟩,δ,ht,by simp [δ,hz],
    hr.mono fun _ hq => hq.2⟩
  filter_upwards [hh,hr] with q hq hr'
  rw [hr'.1]; exact hq

#print axioms ErrorBound.solution
#print axioms small_inverse
#print axioms Deviates.invert
end Closing.Saddle
