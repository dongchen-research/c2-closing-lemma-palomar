module

public import ClosingVerification.PassageNormalizedBounds

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Four terminal estimates on all affine families of boundary data
with a common set of scalar bounds. -/

noncomputable section
namespace Closing.Local.Split.BoxForm
open Filter Topology Angular Saddle Saddle.GraphGrowth Passage Finset Saddle.Centered StripDomain
open scoped NNReal
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {X W E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Space X Y ℝ W → Space X Y ℝ W} {O : X ≃ₗᵢ[ℝ] X}
    {β A Λ σ C R γ δ M C₁ H K ω : ℝ} {ε : ℝ≥0}
    {B : BoxForm G O β A Λ σ C ε}
    {n : ℕ} {F : Space X Y ℝ W → Saddle.Path n (X × Y) (ℝ × W)}
    {s : E → X × Y} {u : E → ℝ × W} {x : E}


section Helpers
variable {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f g : E → V} {r : ℝ}

private theorem jet_comp {q : V → Z} (hq : ContDiff ℝ 2 q) (hf : ContDiff ℝ 2 f)
    (hm : 1 ≤ M) (h : j1 f x ≤ M) :
    ‖jetAt (q ∘ f) x‖ ≤ M * ‖jetAt q (f x)‖ := by
  rw [jetAt,Prod.norm_def]
  refine max_le ((jetAt_size q _).trans (le_mul_of_one_le_left (norm_nonneg _) hm)) ?_
  rw [mul_comm M]
  refine (j1_comp hq hf x).trans (mul_le_mul ?_ h (j1_nonneg _ _) (norm_nonneg _))
  rw [j1,jetAt,Prod.norm_def]
  exact le_max_right _ _

private theorem project_j2 (L : V →L[ℝ] Z) (hl : ∀ a, ‖L a‖ ≤ ‖a‖)
    (hf : ContDiff ℝ 2 f) (x : E) : j2 (L ∘ f) x ≤ j2 f x :=
  (j2_left L hf x).trans (mul_le_of_le_one_left (j2_nonneg _ _)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by simpa using hl a))

private theorem linear_zero (L : V →L[ℝ] Z)
    (hf : ContDiff ℝ 2 f) (h : j2 f x = 0) : j2 (L ∘ f) x = 0 := by
  have hh := j2_left L hf x
  rw [h,mul_zero] at hh
  exact hh.antisymm (j2_nonneg _ _)

private theorem terminal_sub (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hr : r ≠ 0) (hs : j2 f x ≤ ω*|r|) (ht : j2 g x = 0)
    (h : ‖r⁻¹ • jetAt f x - jetAt g x‖ ≤ ω) :
    NormJet (fun y => r⁻¹ • f y - g y) x ω := by
  let L := r⁻¹ • ContinuousLinearMap.id ℝ V
  have hL : ‖L‖ ≤ |r|⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖r⁻¹ • v‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_inv]
  have h₁ : j2 (L ∘ f) x ≤ ω :=
    (j2_left L hf x).trans ((mul_le_mul hL hs (j2_nonneg _ _) (by positivity)).trans
      (by rw [mul_comm ω,inv_mul_cancel_left₀ (abs_ne_zero.mpr hr)]))
  have hc : ContDiff ℝ 2 (L ∘ f) := L.contDiff.comp hf
  refine ⟨(hc.sub hg).contDiffAt,?_,?_,?_⟩
  · exact (norm_fst_le _).trans h
  · have he : fderiv ℝ (fun y => r⁻¹ • f y - g y) x = r⁻¹ • fderiv ℝ f x - fderiv ℝ g x :=
      (((df hf x).hasFDerivAt.const_smul _).sub (df hg x).hasFDerivAt).fderiv
    rw [he]
    exact (norm_snd_le _).trans h
  · exact (j2_sub hc hg x).trans ((add_le_add h₁ ht.le).trans (by rw [add_zero]))

private theorem terminal_fast {a D : ℝ} (hf : ContDiff ℝ 2 f) (ha : 0 ≤ a)
    (had : a ≤ D) (hd : 0 < D) (hn : 1 ≤ n) (hR : 0 ≤ R)
    (h : ‖jetAt f x‖ ≤ a^n*R) (hh : j2 f x ≤ ω*D^n) (hw : a/D*R ≤ ω) :
    NormJet (fun y => (D^n)⁻¹ • f y) x ω := by
  have h₁ : a^n*R ≤ ω*D^n := by
    rw [← div_le_iff₀ (by positivity : 0 < D^n),mul_div_right_comm,← div_pow]
    exact le_trans (mul_le_mul_of_nonneg_right (by
      simpa using pow_le_pow_of_le_one (div_nonneg ha hd.le)
        ((div_le_one hd).mpr had) hn) hR) hw
  have h₂ : NormJet f x (ω*D^n) :=
    ⟨hf.contDiffAt,(norm_fst_le _).trans (h.trans h₁),
      (norm_snd_le _).trans (h.trans h₁),hh⟩
  exact (h₂.scale _).mono (by
    rw [abs_of_pos (by positivity : 0 < (D^n)⁻¹),mul_comm ω,inv_mul_cancel_left₀ (by positivity)])

private theorem clock_linear (O : X ≃ₗᵢ[ℝ] X) (n : ℕ) :
    ∃ L : X →L[ℝ] X, ⇑L = O^[n] := by
  induction n with
  | zero => exact ⟨ContinuousLinearMap.id ℝ X,rfl⟩
  | succ n ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨O.toContinuousLinearEquiv.toContinuousLinearMap.comp L,?_⟩
    funext y
    rw [Function.iterate_succ_apply',← hL]
    rfl

private theorem clock_norm (O : X ≃ₗᵢ[ℝ] X) (n : ℕ) (y z : X) (r : ℝ) :
    ‖r • y - O^[n] z‖ = ‖r • O.symm^[n] y - z‖ := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply O.symm,← ih,
      ← O.norm_map (r • O.symm y - O^[n] z),map_sub,map_smul,O.apply_symm_apply]

end Helpers


theorem Solves.normalized_clock (h : B.Solves F) (hf : ContDiff ℝ 2 F)
    (b : Budget β A Λ σ γ δ R M C₁ H K ω ε) (a : AffineEnds s u x n β γ R M ε)
    (p : Prepared F s u x β Λ σ R M ε) :
    NormJet (fun y => ((-β)^n)⁻¹ • (sAt F n (pair s u y)).1 - O^[n] (s y).1) x ω := by
  let z := pair s u x
  let D := ((ε:ℝ)*stableFactor ε β R)/β*R
  let q := fun j w => (sAt F j w).1
  have hc (j : ℕ) : ContDiff ℝ 2 (q j) := (smooth_curve hf j).fst.fst
  obtain ⟨L,hL⟩ := clock_linear O n
  have h₁ : solved (contracting O B.H β) (expanding B.M B.ha)
      (fun x => (B.u x).1) (fun x => (B.u x).2) F := h
  have h₀ : q 0 ∘ pair s u = fun y => (s y).1 := by
    unfold q
    rw [(endpoint_formulas h₁).1]
    rfl
  obtain ⟨hv,hd⟩ := h.clock hf z b.hR p.size p.decay
  let f := fun w => ((-β)^n)⁻¹ • q n w - (L ∘ q 0) w
  have cf : ContDiff ℝ 2 f := ((hc n).const_smul _).sub (L.contDiff.comp (hc 0))
  have hj : ‖jetAt f z‖ ≤ D := by
    rw [jetAt,Prod.norm_def]
    apply max_le
    · change ‖((-β)^n)⁻¹ • q n z - L (q 0 z)‖ ≤ D
      rw [hL,clock_norm]
      exact hv
    · apply ContinuousLinearMap.opNorm_le_bound
      · exact (norm_nonneg _).trans hv
      intro v
      have he : fderiv ℝ f z = ((-β)^n)⁻¹ • fderiv ℝ (q n) z - L.comp (fderiv ℝ (q 0) z) :=
        (((df (hc n) z).hasFDerivAt.const_smul _).sub
          (L.hasFDerivAt.comp z (df (hc 0) z).hasFDerivAt)).fderiv
      rw [he]
      change ‖((-β)^n)⁻¹ • fderiv ℝ (q n) z v - L (fderiv ℝ (q 0) z v)‖ ≤ D*‖v‖
      rw [hL,clock_norm]
      exact hd v
  have hb := B.hb
  have hr : (-β)^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hb.ne')
  have hm : 1 ≤ 2*M := by linarith [b.small]
  have hh : ‖jetAt (f ∘ pair s u) x‖ ≤ ω :=
    (jet_comp cf p.pair_smooth hm p.pair_small).trans
      ((mul_le_mul_of_nonneg_left hj (zero_le_one.trans hm)).trans b.weakS)
  rw [← hL]
  refine terminal_sub (f := q n ∘ pair s u) (g := L ∘ (fun y => (s y).1))
    ((hc n).comp p.pair_smooth) (L.contDiff.comp a.cs.fst) hr ?_ ?_ ?_
  · have c : ContDiff ℝ 2 (sAt F n ∘ pair s u) := (smooth_curve hf n).fst.comp p.pair_smooth
    have hω : 0 ≤ ω := (norm_nonneg _).trans hh
    refine (project_j2 (ContinuousLinearMap.fst ℝ X Y) norm_fst_le c x).trans
      ((h.stable_hessian hf b p).trans ?_)
    rw [abs_pow,abs_neg,abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
      (by rw [sq]; exact mul_le_of_le_one_left hb.le (B.stable.trans (by norm_num))) _) hω
  · exact linear_zero L a.cs.fst
      (linear_zero (ContinuousLinearMap.fst ℝ X Y) a.cs a.hs)
  · let f₁ := q n ∘ pair s u
    let g₁ := L ∘ (fun y => (s y).1)
    have eq : f ∘ pair s u = fun y => ((-β)^n)⁻¹ • f₁ y - g₁ y := by
      funext y
      exact congrArg (fun v => ((-β)^n)⁻¹ • f₁ y - L v) (congrFun h₀ y)
    have df₁ : DifferentiableAt ℝ f₁ x := df ((hc n).comp p.pair_smooth) x
    have dg₁ : DifferentiableAt ℝ g₁ x := df (L.contDiff.comp a.cs.fst) x
    have he : jetAt (f ∘ pair s u) x = ((-β)^n)⁻¹ • jetAt f₁ x - jetAt g₁ x := by
      rw [eq]
      exact Prod.ext rfl ((df₁.hasFDerivAt.const_smul _).sub dg₁.hasFDerivAt).fderiv
    rw [he] at hh
    exact hh

#print axioms Solves.normalized_clock


theorem Solves.normalized_fast (h : B.Solves F) (hf : ContDiff ℝ 2 F) (hn : 1 ≤ n)
    (b : Budget β A Λ σ γ δ R M C₁ H K ω ε) (a : AffineEnds s u x n β γ R M ε)
    (p : Prepared F s u x β Λ σ R M ε) :
    NormJet (fun y => (β^(2*n))⁻¹ • (sAt F n (pair s u y)).2) x ω ∧
    NormJet (fun y => (δ^n)⁻¹ • (uAt F 0 (pair s u y)).2) x ω := by
  have hβ := B.hb
  have hm : 1 ≤ 2*M := by linarith [b.small]
  have hm₀ := zero_le_one.trans hm
  have hΛ := (norm_nonneg _).trans B.dh.le
  have hσ := (norm_nonneg _).trans B.dm.le
  rw [pow_mul β 2]
  constructor
  · have c : ContDiff ℝ 2 (sAt F n ∘ pair s u) := (smooth_curve hf n).fst.comp p.pair_smooth
    refine terminal_fast c.snd (by positivity) b.low (by positivity) hn
      (mul_nonneg hm₀ b.hR) ?_ ?_ b.fastS
    · have hq : ContDiff ℝ 2 (low ∘ curve F n) := (smooth_curve hf n).fst.snd
      refine (jet_comp hq p.pair_smooth hm p.pair_small).trans
        ((mul_le_mul_of_nonneg_left (p.left n le_rfl) hm₀).trans ?_)
      rw [mul_left_comm]
    · exact (project_j2 (ContinuousLinearMap.snd ℝ X Y) norm_snd_le c x).trans
        (h.stable_hessian hf b p)
  · have c : ContDiff ℝ 2 (uAt F 0 ∘ pair s u) := (smooth_curve hf 0).snd.comp p.pair_smooth
    refine terminal_fast c.snd (by positivity) b.high b.hδ hn
      (mul_nonneg hm₀ b.hR) ?_ ?_ b.fastU
    · have hq : ContDiff ℝ 2 (high ∘ curve F 0) := (smooth_curve hf 0).snd.snd
      refine (jet_comp hq p.pair_smooth hm p.pair_small).trans
        ((mul_le_mul_of_nonneg_left (p.right 0 (Nat.zero_le _)) hm₀).trans ?_)
      rw [Nat.sub_zero,mul_left_comm]
    · exact (project_j2 (ContinuousLinearMap.snd ℝ ℝ W) norm_snd_le c x).trans
        (h.unstable_hessian hf b a p b.ds b.du)

#print axioms Solves.normalized_fast


theorem Solves.normalized_scalar (h : B.Solves F) (hf : ContDiff ℝ 2 F)
    (b : Budget β A Λ σ γ δ R M C₁ H K ω ε) (a : AffineEnds s u x n β γ R M ε)
    (p : Prepared F s u x β Λ σ R M ε) :
    NormJet (fun y => ((β/A)^n)⁻¹ • (uAt F 0 (pair s u y)).1 - ((-β)^n)⁻¹ • (u y).1) x ω := by
  have hw : solved (contracting O B.H β) (expanding B.M B.ha)
      (fun x => (B.u x).1) (fun x => (B.u x).2) F := h
  have hβ := B.hb
  have ha := B.ha
  have hσ := (norm_nonneg _).trans B.dm.le
  have hm : 1 ≤ 2*M := by linarith [b.small]
  have hm₀ := zero_le_one.trans hm
  have hR := b.hR
  let S := fun j => sAt F j ∘ pair s u
  let T := fun j y => (uAt F j (pair s u y)).1
  let Z := fun j y => (uAt F j (pair s u y)).2
  let τ := fun y => ((-β)^n)⁻¹ • (u y).1
  have hcs (j : ℕ) : ContDiff ℝ 2 (S j) := (smooth_curve hf j).fst.comp p.pair_smooth
  have hct (j : ℕ) : ContDiff ℝ 2 (T j) := (smooth_curve hf j).snd.fst.comp p.pair_smooth
  have hcz (j : ℕ) : ContDiff ℝ 2 (Z j) := (smooth_curve hf j).snd.snd.comp p.pair_smooth
  have hτ : ContDiff ℝ 2 τ := a.cu.fst.const_smul _
  have ht : ‖jetAt τ x‖ ≤ M := by
    have hp : ‖jetAt (fun y => (u y).1) x‖ ≤ M*β^n := by
      rw [jetAt,Prod.norm_def]
      refine max_le a.weak ?_
      have hfst : ‖ContinuousLinearMap.fst ℝ ℝ W‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simpa using norm_fst_le y
      exact (j1_left (ContinuousLinearMap.fst ℝ ℝ W) a.cu x).trans
        ((mul_le_of_le_one_left (j1_nonneg _ _) hfst).trans a.ju)
    rw [jetAt_smul (df a.cu.fst x),norm_smul,Real.norm_eq_abs,abs_inv,abs_pow,
      abs_neg,abs_of_pos hβ,inv_mul_le_iff₀ (by positivity),mul_comm]
    exact hp
  have ha' : 1 ≤ A := by
    have h₁ : A⁻¹ ≤ 1 := B.unstable.trans (by norm_num)
    rwa [inv_le_one₀ ha] at h₁
  have he : T n = fun y => (-β)^n • τ y := by
    funext y
    unfold T τ
    rw [(endpoint_formulas hw).2,smul_inv_smul₀ (pow_ne_zero _ (neg_ne_zero.mpr hβ.ne'))]
    rfl
  have hstep (j : ℕ) (hj : j < n) :
      T (j+1) = fun y => (-A) • T j y + (B.u (S j y,T j y,Z j y)).2.1 := by
    funext y
    exact congrArg (fun v => v.2.1) (eq_curve h j hj (pair s u y))
  have hj (j : ℕ) (hj : j < n) : ‖jetAt (S j) x‖ * ‖jetAt (Z j) x‖ ≤
      K * (β^j*(2*σ)^(n-j)) := by
    have hs : ‖jetAt (sAt F j) (pair s u x)‖ ≤ stableFactor ε β R * β^j := by
      rw [jetAt,Prod.norm_def]
      exact le_trans (max_le (le_add_of_nonneg_right (j1_nonneg _ _))
        (le_add_of_nonneg_left (norm_nonneg _))) (p.decay j hj.le)
    have hs' : ContDiff ℝ 2 (sAt F j) := (smooth_curve hf j).fst
    have hz' : ContDiff ℝ 2 (high ∘ curve F j) := (smooth_curve hf j).snd.snd
    have hs'' := (jet_comp hs' p.pair_smooth hm p.pair_small).trans
      (mul_le_mul_of_nonneg_left hs hm₀)
    have hz'' := (jet_comp hz' p.pair_smooth hm p.pair_small).trans
      (mul_le_mul_of_nonneg_left (p.right j hj.le) hm₀)
    refine (mul_le_mul hs'' hz'' (norm_nonneg _) ((norm_nonneg _).trans hs'')).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right b.hk' (by positivity)))
    exact le_of_eq (by ring)
  have hsum : ∑ j ∈ range n, ‖jetAt (fun y => (S j y,T j y,Z j y)) x‖ ≤ 2*M*R := by
    have h₁ := jet_mass hf (pair s u x) p.size
    have h₂ := (sub_mass (x := fun j => ‖jetAt (curve F j) (pair s u x)‖)
      (fun _ _ => norm_nonneg _) (Nat.le_succ n)).trans h₁
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ hm₀)
    rw [Finset.mul_sum]
    exact sum_le_sum fun j _ => jet_comp (smooth_curve hf j) p.pair_smooth hm p.pair_small
  have hj' := weak_jet_t B.hc B.hp ha' hβ (by positivity : 0 ≤ 2*σ) b.slope b.hk
    (fun j _ => df (hcs j) x) (fun j _ => df (hct j) x) (fun j _ => df (hcz j) x)
    (df hτ x) hstep he hj hsum b.hj
  refine terminal_sub (hct 0) hτ (by positivity : (β/A)^n ≠ 0) ?_ ?_ ?_
  · have hu : ContDiff ℝ 2 (uAt F 0 ∘ pair s u) := (smooth_curve hf 0).snd.comp p.pair_smooth
    rw [abs_of_pos (by positivity : 0 < (β/A)^n)]
    refine (project_j2 (ContinuousLinearMap.fst ℝ ℝ W) norm_fst_le hu x).trans
      (h.unstable_hessian hf b a p b.gs ?_)
    exact div_le_div_of_nonneg_right (by
      rw [sq]; exact mul_le_of_le_one_left hβ.le (B.stable.trans (by norm_num))) ha.le
  · exact linear_zero (((-β)^n)⁻¹ • ContinuousLinearMap.fst ℝ ℝ W) a.cu a.hu
  · rw [div_pow,inv_div]
    refine hj'.trans (le_trans ?_ b.weakU)
    have hk := zero_le_one.trans b.hk
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left ht (by positivity)) le_rfl) (by positivity)) (by positivity)

theorem Solves.normalized (h : B.Solves F) (hf : ContDiff ℝ 2 F) (hn : 1 ≤ n)
    (b : Budget β A Λ σ γ δ R M C₁ H K ω ε) (a : AffineEnds s u x n β γ R M ε) :
    Terminals O F s u x β A δ ω := by
  have p := h.prepare hf b a
  obtain ⟨hl,hr⟩ := h.normalized_fast hf hn b a p
  exact ⟨h.normalized_clock hf b a p,h.normalized_scalar hf b a p,hl,hr⟩

#print axioms Solves.normalized_scalar
#print axioms Solves.normalized

end Closing.Local.Split.BoxForm
