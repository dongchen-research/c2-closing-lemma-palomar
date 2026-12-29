module

public import ClosingVerification.LinkScaled

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Local two-jet bounds for the actual matching residual. The stable
Hessians of the old links enter multiplied by the derivative error of
the corresponding cell. Only values at the solved chain are used. -/
noncomputable section
namespace Closing.LinkRound
open Filter Topology
set_option maxHeartbeats 950000

section Calculus

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E}

theorem second_post_linear (L : F →L[ℝ] G) {f : E → F}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    L (second f x v w) = second (L ∘ f) x v w := by
  rw [second_comp L.contDiff.contDiffAt hf,L.fderiv,second_linear]
  simp

theorem second_pre_linear (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    {f : F → G} (hf : ContDiffAt ℝ 2 f (L x)) :
    ‖second (f ∘ L) x‖ ≤ ‖second f (L x)‖ := by
  apply (norm_second_comp hf L.contDiff.contDiffAt).trans
  rw [second_linear,@norm_zero (E →L[ℝ] E →L[ℝ] F) _,mul_zero,zero_add,L.fderiv]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hL)

theorem second_sub {f g : E → F} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    second (f - g) x = second f x - second g x := by
  have he : fderiv ℝ (f - g) =ᶠ[𝓝 x] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with t ht hu
    exact fderiv_sub (ht.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num))
  unfold second
  rw [he.fderiv_eq]
  exact fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

theorem second_pair_le {f : E → F} {g : E → G}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    {K : ℝ} (hf' : ‖second f x‖ ≤ K) (hg' : ‖second g x‖ ≤ K) :
    ‖second (fun y => (f y,g y)) x‖ ≤ K := by
  have hK : 0 ≤ K := le_trans (by positivity) hf'
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have h := hf.prodMk hg
  rw [Prod.norm_def]
  apply max_le
  · rw [show (second (fun y => (f y,g y)) x v w).1 = second f x v w from
      second_post_linear (ContinuousLinearMap.fst ℝ F G) h v w]
    exact (norm_second f x v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by assumption) (norm_nonneg _)) (norm_nonneg _))
  · rw [show (second (fun y => (f y,g y)) x v w).2 = second g x v w from
      second_post_linear (ContinuousLinearMap.snd ℝ F G) h v w]
    exact (norm_second g x v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by assumption) (norm_nonneg _)) (norm_nonneg _))

end Calculus

abbrev Joint (S U : Type*) := Triple S U × Inside S U
variable {S U A B : Type*}
  [NormedAddCommGroup S] [NormedAddCommGroup U] [NormedSpace ℝ S] [NormedSpace ℝ U]
  [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedSpace ℝ A] [NormedSpace ℝ B]

def argLinear (j : Fin 4) : Joint S U →L[ℝ] Triple S U where
  toFun x := arg x.1 x.2 j
  map_add' x y := by fin_cases j <;> rfl
  map_smul' a x := by fin_cases j <;> rfl
  cont := by fin_cases j <;> simp [arg] <;> exact ⟨by fun_prop,by fun_prop,by fun_prop⟩

theorem norm_argLinear (j : Fin 4) : ‖argLinear (S := S) (U := U) j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,← dist_zero_right,← dist_zero_right x,
    ← (argLinear (S := S) (U := U) j).map_zero]
  exact Data.arg_le x.1 0 x.2 0 j

namespace Data

def rowInput (d : Data S U A B) (i : Fin 3) (p : Joint S U) :=
  d.input p.1 p.2 i

/-- The bounds used for the passage cell at its actual input. The
stable contribution to its first derivative is at most ε. -/
structure CellJet (C : ℝ × B × A → Triple S U) (x : ℝ × B × A) (Kf ε : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 C x
  first : ∀ v, ‖fderiv ℝ C x v‖ ≤ 2 * ‖v.1‖ + ε * ‖v.2‖
  hessian : ‖second C x‖ ≤ Kf + ε

/-- The old link estimates are evaluated at the four triples that are
actually attained. No derivative bound on the unknown solution occurs. -/
structure Jets (d : Data S U A B) (p : Joint S U) (KF KS Kf ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  scalar : ∀ j, ContDiffAt ℝ 2 (d.F j) (arg p.1 p.2 j) ∧
    ‖second (d.F j) (arg p.1 p.2 j)‖ ≤ KF
  left : ∀ j, ContDiffAt ℝ 2 (d.L j) (arg p.1 p.2 j) ∧
    ‖second (d.L j) (arg p.1 p.2 j)‖ ≤ KS
  right : ∀ j, ContDiffAt ℝ 2 (d.R j) (arg p.1 p.2 j) ∧
    ‖second (d.R j) (arg p.1 p.2 j)‖ ≤ KS
  cell : ∀ i, CellJet (d.C i) (d.rowInput i p) Kf ε

variable {d : Data S U A B} {p : Joint S U} {KF KS Kf ε : ℝ}

omit [NormedSpace ℝ S] [NormedSpace ℝ U] [NormedSpace ℝ A] [NormedSpace ℝ B] in
theorem Bounds.dist_input (h : d.Bounds) {t : Joint S U}
    (hp : p ∈ d.tube) (ht : t ∈ d.tube) (i : Fin 3) :
    dist (d.rowInput i t) (d.rowInput i p) ≤ 2 * dist t p := by
  have ha (j : Fin 4) : dist (arg t.1 t.2 j) (arg p.1 p.2 j) ≤ dist t p :=
    arg_le _ _ _ _ _
  have hv := h.old i.castSucc _ (ht.1 _) _ (hp.1 _)
  have hu := h.old i.succ _ (ht.1 _) _ (hp.1 _)
  have hh : dist (arg t.1 t.2 i.castSucc).1 (arg p.1 p.2 i.castSucc).1 ≤ dist t p :=
    (le_max_left _ _).trans (ha _)
  have hd := dist_nonneg (x := t) (y := p)
  rw [rowInput,rowInput,input,input,Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff]
  exact ⟨hv.1.trans (by linarith only [hh,ha i.castSucc,hd]),
    hv.2.2.trans ((ha _).trans (by linarith)),hu.2.1.trans ((ha _).trans (by linarith))⟩

theorem Bounds.norm_input (h : d.Bounds) (hp : d.tube ∈ 𝓝 p) (i : Fin 3) :
    ‖fderiv ℝ (d.rowInput i) p‖ ≤ 2 := by
  apply norm_fderiv_le_of_lip' ℝ (by norm_num)
  filter_upwards [hp] with t ht
  rw [← dist_eq_norm,← dist_eq_norm]
  exact h.dist_input (mem_of_mem_nhds hp) ht i

namespace Jets
variable (j : Jets d p KF KS Kf ε)

include j in
theorem terminal_bound :
    ContDiffAt ℝ 2 (Function.uncurry d.terminal) p ∧
    ‖second (Function.uncurry d.terminal) p‖ ≤ KF := by
  let L := argLinear (S := S) (U := U) 3
  have ht : ContDiffAt ℝ 2 (d.F 3) (L p) := (j.scalar 3).1
  exact ⟨ht.comp p L.contDiff.contDiffAt,
    (second_pre_linear L (norm_argLinear _) ht).trans (j.scalar 3).2⟩

include j in
theorem input_jet (i : Fin 3) :
    ContDiffAt ℝ 2 (d.rowInput i) p ∧
    ‖second (Prod.fst ∘ d.rowInput i) p‖ ≤ KF ∧
    ‖second (Prod.snd ∘ d.rowInput i) p‖ ≤ KS := by
  let L := argLinear (S := S) (U := U) i.castSucc
  let R := argLinear (S := S) (U := U) i.succ
  have ha : ContDiffAt ℝ 2 (d.F i.castSucc) (L p) := (j.scalar _).1
  have hb : ContDiffAt ℝ 2 (d.R i.castSucc) (L p) := (j.right _).1
  have hc : ContDiffAt ℝ 2 (d.L i.succ) (R p) := (j.left _).1
  have a := ha.comp p L.contDiff.contDiffAt
  have b := hb.comp p L.contDiff.contDiffAt
  have c := hc.comp p R.contDiff.contDiffAt
  exact ⟨a.prodMk (b.prodMk c),
    (second_pre_linear L (norm_argLinear _) ha).trans (j.scalar _).2,
    second_pair_le b c ((second_pre_linear L (norm_argLinear _) hb).trans (j.right _).2)
      ((second_pre_linear R (norm_argLinear _) hc).trans (j.left _).2)⟩

end Jets

/-- The comparison output has the scalar passage as first coordinate
and zero fast entries. These two derivative estimates follow directly
from the cell error and the scalar passage bounds. -/
theorem CellJet.of_comparison {C : ℝ × B × A → Triple S U} {x : ℝ × B × A}
    {f : ℝ → ℝ} (hc : ContDiffAt ℝ 2 C x) (hf : ContDiffAt ℝ 2 f x.1)
    (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (hs : |deriv f x.1| ≤ 5/4) (hk : ‖second f x.1‖ ≤ Kf)
    (h₁ : ‖fderiv ℝ (C - fun y => (f y.1,0,0)) x‖ ≤ ε)
    (h₂ : ‖second (C - fun y => (f y.1,0,0)) x‖ ≤ ε) :
    CellJet C x Kf ε := by
  let L := ContinuousLinearMap.fst ℝ ℝ (B × A)
  let R := ContinuousLinearMap.inl ℝ ℝ (S × U)
  let P := R ∘ (f ∘ L)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact le_max_left _ _
  have ht : ContDiffAt ℝ 2 f (L x) := hf
  have hu := ht.comp x L.contDiff.contDiffAt
  have hp : ContDiffAt ℝ 2 P x := R.contDiff.contDiffAt.comp x hu
  have rh (v : ℝ) : ‖R v‖ = ‖v‖ := by
    change ‖(v,(0 : S × U))‖ = _
    simp [Prod.norm_def]
  have hR : ‖R‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul,rh]
  change ‖fderiv ℝ (C - P) x‖ ≤ ε at h₁
  change ‖second (C - P) x‖ ≤ ε at h₂
  rw [fderiv_sub (hc.differentiableAt (by norm_num)) (hp.differentiableAt (by norm_num))] at h₁
  rw [second_sub hc hp] at h₂
  refine ⟨hc,?_,?_⟩
  · intro v
    have h₃ : ‖(fderiv ℝ C x - fderiv ℝ P x) v‖ ≤ ε * ‖v‖ :=
      ((fderiv ℝ C x - fderiv ℝ P x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    have hd : ‖fderiv ℝ f (L x)‖ ≤ 5/4 := by
      rw [← norm_deriv_eq_norm_fderiv,Real.norm_eq_abs]; exact hs
    have h₄ : ‖fderiv ℝ P x v‖ ≤ 5/4 * ‖v.1‖ := by
      unfold P
      rw [fderiv_comp _ R.differentiableAt (hu.differentiableAt (by norm_num)),
        fderiv_comp _ (ht.differentiableAt (by norm_num)) L.differentiableAt,
        R.fderiv,L.fderiv,ContinuousLinearMap.comp_apply,rh,ContinuousLinearMap.comp_apply]
      exact ((fderiv ℝ f (L x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    change ‖fderiv ℝ C x v - fderiv ℝ P x v‖ ≤ ε * ‖v‖ at h₃
    have hv : ‖v‖ ≤ ‖v.1‖ + ‖v.2‖ := max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
    linarith only [norm_le_norm_sub_add (fderiv ℝ C x v) (fderiv ℝ P x v),h₃,h₄,
      mul_le_mul_of_nonneg_left hv he,mul_le_mul_of_nonneg_right he' (norm_nonneg v.1),
      norm_nonneg v.1]
  · have h₃ : ‖second P x‖ ≤ Kf := by
      apply (norm_second_comp R.contDiff.contDiffAt hu).trans
      rw [second_linear,@norm_zero (ℝ →L[ℝ] ℝ →L[ℝ] Triple S U) _,zero_mul,add_zero,R.fderiv]
      apply le_trans _ ((second_pre_linear L hL ht).trans hk)
      exact mul_le_of_le_one_left (by positivity) hR
    exact (norm_le_norm_sub_add (second C x) (second P x)).trans
      ((add_le_add h₂ h₃).trans_eq (add_comm _ _))

/-- The scalar Hessian has coefficient 2, while the two stable
Hessians have coefficient ε. The maximum norm avoids a count of rows. -/
theorem CellJet.comp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {C : ℝ × B × A → Triple S U} {g : E → ℝ × B × A}
    (hc : CellJet C (g x) Kf ε) (he : 0 ≤ ε)
    (hg : ContDiffAt ℝ 2 g x) (h₁ : ‖fderiv ℝ g x‖ ≤ 2)
    (hF : ‖second (Prod.fst ∘ g) x‖ ≤ KF) (hS : ‖second (Prod.snd ∘ g) x‖ ≤ KS) :
    ‖second (C ∘ g) x‖ ≤ 2*KF + ε*KS + 4*(Kf+ε) := by
  have hf : 0 ≤ KF := le_trans (by positivity) hF
  have hs : 0 ≤ KS := le_trans (by positivity) hS
  have hk : 0 ≤ Kf + ε := le_trans (by positivity) hc.hessian
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have hfv : ‖(second g x v w).1‖ ≤ KF*‖v‖*‖w‖ := by
    have h := second_post_linear (ContinuousLinearMap.fst ℝ ℝ (B × A)) hg v w
    change (second g x v w).1 = second (Prod.fst ∘ g) x v w at h
    rw [h]
    exact (norm_second _ x v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hF (norm_nonneg _)) (norm_nonneg _))
  have hsv : ‖(second g x v w).2‖ ≤ KS*‖v‖*‖w‖ := by
    have h := second_post_linear (ContinuousLinearMap.snd ℝ ℝ (B × A)) hg v w
    change (second g x v w).2 = second (Prod.snd ∘ g) x v w at h
    rw [h]
    exact (norm_second _ x v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hS (norm_nonneg _)) (norm_nonneg _))
  have hv (a : E) : ‖fderiv ℝ g x a‖ ≤ 2 * ‖a‖ :=
    ((fderiv ℝ g x).le_opNorm a).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  have hL := (hc.first (second g x v w)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hfv (by norm_num))
      (mul_le_mul_of_nonneg_left hsv he))
  have hR := (norm_second C (g x) (fderiv ℝ g x v) (fderiv ℝ g x w)).trans
    (mul_le_mul (mul_le_mul hc.hessian (hv v) (norm_nonneg _) hk) (hv w)
      (by positivity) (by positivity))
  rw [second_comp hc.smooth hg]
  exact (norm_add_le _ _).trans ((add_le_add hL hR).trans_eq (by ring))

namespace Jets
variable (j : Jets d p KF KS Kf ε)

include j in
theorem H_smooth : ContDiffAt ℝ 2 (Function.uncurry d.H) p := by
  apply contDiffAt_pi.mpr
  intro i
  exact (j.cell i).smooth.comp p (j.input_jet i).1

include j in
theorem H_bound (h : d.Bounds) (hp : d.tube ∈ 𝓝 p) :
    ‖second (Function.uncurry d.H) p‖ ≤ 2*KF + ε*KS + 4*(Kf+ε) := by
  have row (i : Fin 3) : ‖second (d.C i ∘ d.rowInput i) p‖ ≤ 2*KF + ε*KS + 4*(Kf+ε) := by
    obtain ⟨hc,hF,hS⟩ := j.input_jet i
    exact (j.cell i).comp_bound j.nonneg hc (h.norm_input hp i) hF hS
  have hk : 0 ≤ 2*KF + ε*KS + 4*(Kf+ε) := le_trans (by positivity) (row 0)
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let P : Inside S U →L[ℝ] Triple S U := ContinuousLinearMap.proj i
  have he : (second (Function.uncurry d.H) p v w) i =
      second (d.C i ∘ d.rowInput i) p v w := second_post_linear P j.H_smooth v w
  rw [he]
  exact (norm_second _ p v w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (row i) (norm_nonneg _)) (norm_nonneg _))

include j in
theorem residual_smooth : ContDiffAt ℝ 2 d.residualMap p :=
  contDiffAt_fst.prodMk (contDiffAt_snd.sub j.H_smooth)

include j in
theorem residual_bound (h : d.Bounds) (hp : d.tube ∈ 𝓝 p) :
    ‖second d.residualMap p‖ ≤ 2*KF + ε*KS + 4*(Kf+ε) := by
  let L := ContinuousLinearMap.fst ℝ (Triple S U) (Inside S U)
  let R := ContinuousLinearMap.snd ℝ (Triple S U) (Inside S U)
  have hh := j.H_bound h hp
  have hk : 0 ≤ 2*KF + ε*KS + 4*(Kf+ε) := le_trans (by positivity) hh
  have hR : ContDiffAt ℝ 2 (⇑R - Function.uncurry d.H) p := R.contDiff.contDiffAt.sub j.H_smooth
  refine second_pair_le L.contDiff.contDiffAt hR ?_ ?_
  · rw [second_linear,@norm_zero (Joint S U →L[ℝ] Joint S U →L[ℝ] Triple S U) _]
    exact hk
  · rw [second_sub R.contDiff.contDiffAt j.H_smooth,second_linear,zero_sub,
      @norm_neg (Joint S U →L[ℝ] Joint S U →L[ℝ] Inside S U) _ _]
    exact hh

variable {z : Triple S U} {a q δ r K M : ℝ}

theorem regular (hj : Jets d (d.graph z) KF KS Kf ε)
    (hs : d.Solves z (d.solution z)) (hp : d.tube ∈ 𝓝 (d.graph z)) : d.Regular z :=
  ⟨hs,hp,hj.residual_smooth,hj.terminal_bound.1⟩

theorem curvature_bound (hj : Jets d (d.graph z) KF KS Kf ε)
    (h : d.Bounds) (hp : d.tube ∈ 𝓝 (d.graph z)) :
    d.curvature z ≤ 9216 * (KF + Kf + ε*(1+KS)) := by
  have hK : 0 ≤ KF := le_trans (by positivity) hj.terminal_bound.2
  have hS : 0 ≤ KS := le_trans (by positivity) (hj.left 0).2
  unfold curvature
  linarith only [hj.residual_bound h hp,hj.terminal_bound.2,hK,mul_nonneg hj.nonneg hS]

variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ U]

/-- The full Hessian estimate of §5, with both free fast variables. -/
theorem second_round (hj : Jets d (d.graph (endData q δ z)) KF KS Kf ε)
    (h : d.Bounds) (hs : d.Solves (endData q δ z) (d.solution (endData q δ z)))
    (hp : d.tube ∈ 𝓝 (d.graph (endData q δ z)))
    (ha : 0 < a) (hδ : 0 ≤ δ) (hq : δ ≤ q) :
    ‖second (d.scaled a q δ) z‖ ≤ q^2/a * (9216 * (KF + Kf + ε*(1+KS))) :=
  (h.second_scaled (hj.regular hs hp) ha hδ hq).trans
    (mul_le_mul_of_nonneg_left (hj.curvature_bound h hp) (by positivity))

/-- Uniform propagation with p and q both allowed to vary. -/
theorem propagate (hj : Jets d (d.graph (endData q δ z)) KF KS Kf ε)
    (h : d.Bounds) (hs : d.Solves (endData q δ z) (d.solution (endData q δ z)))
    (hp : d.tube ∈ 𝓝 (d.graph (endData q δ z))) (hr : 0 < r)
    (ha : r/2 ≤ a) (hδ : 0 ≤ δ) (hq : δ ≤ q) (hq' : q ≤ 2*r)
    (hsmall : 147456*r ≤ 1) (hforce : 147456*r*(Kf + ε*(1+KS)) ≤ KF) :
    ‖second (d.scaled a q δ) z‖ ≤ KF := by
  have hK : 0 ≤ KF := le_trans (by positivity) hj.terminal_bound.2
  have hc : 0 ≤ 9216 * (KF + Kf + ε*(1+KS)) :=
    le_trans (by unfold curvature; positivity) (hj.curvature_bound h hp)
  apply (hj.second_round h hs hp ((half_pos hr).trans_le ha) hδ hq).trans
  apply (mul_le_mul_of_nonneg_right (rate_bound hr ha (hδ.trans hq) hq') hc).trans
  linarith only [hforce,mul_le_mul_of_nonneg_right hsmall hK]

/-- The reached arcs in the tuning argument have passage curvature
bounded by M r, including the small cell errors. -/
theorem tuning (hj : Jets d (d.graph (endData r δ z)) (K*r^2) KS Kf ε)
    (h : d.Bounds) (hs : d.Solves (endData r δ z) (d.solution (endData r δ z)))
    (hp : d.tube ∈ 𝓝 (d.graph (endData r δ z))) (hr : 0 < r)
    (hδ : 0 ≤ δ) (hq : δ ≤ r) (hsmall : 147456*r ≤ 1)
    (hf : Kf + ε*(1+KS) ≤ M*r) (hk : 147456*M ≤ K) :
    ‖second (d.scaled r r δ) z‖ ≤ K*r^2 := by
  apply hj.propagate h hs hp hr (by linarith) hδ hq (by linarith) hsmall
  exact (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 147456*r)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg r)])

/-- The reached arcs in the exclusion argument have passage curvature
bounded by M / √r, with the same error allowance. -/
theorem perturbation (hj : Jets d (d.graph (endData q δ z)) (K*Real.sqrt r) KS Kf ε)
    (h : d.Bounds) (hs : d.Solves (endData q δ z) (d.solution (endData q δ z)))
    (hp : d.tube ∈ 𝓝 (d.graph (endData q δ z))) (hr : 0 < r)
    (ha : r/2 ≤ a) (hδ : 0 ≤ δ) (hq : δ ≤ q) (hq' : q ≤ 2*r)
    (hsmall : 147456*r ≤ 1) (hf : Kf + ε*(1+KS) ≤ M / Real.sqrt r)
    (hk : 147456*M ≤ K) :
    ‖second (d.scaled a q δ) z‖ ≤ K*Real.sqrt r := by
  apply hj.propagate h hs hp hr ha hδ hq hq' hsmall
  apply (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 147456*r)).trans
  rw [← mul_div_assoc,div_le_iff₀ (Real.sqrt_pos.mpr hr),mul_assoc K,Real.mul_self_sqrt hr.le]
  linarith only [mul_le_mul_of_nonneg_right hk hr.le]

end Jets

/-- Section 5's explicit tolerances. With the full-arc Hessian bound
M/r the term lost to the stable ends is still at most r^10. -/
theorem end_error {r M ε KS : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hm : (1+M)*r ≤ 1) (hS : 0 ≤ KS) (hS' : KS ≤ M/r) (he : ε ≤ r^32) :
    ε*(1+KS) ≤ r^10 := by
  have hs : r*(1+KS) ≤ 1+M := by
    linarith only [(le_div_iff₀ hr).mp hS',hr']
  calc
    _ ≤ r^32*(1+KS) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = r^30 * (r*(1+KS)*r) := by ring
    _ ≤ r^30 * 1 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hs hr.le).trans hm) (by positivity)
    _ ≤ r^10 := by rw [mul_one]; exact pow_le_pow_of_le_one hr.le hr' (by decide)

#print axioms end_error
#print axioms CellJet.of_comparison
#print axioms Jets.residual_bound
#print axioms Jets.terminal_bound
#print axioms Jets.second_round
#print axioms Jets.tuning
#print axioms Jets.perturbation
end Data
end Closing.LinkRound
