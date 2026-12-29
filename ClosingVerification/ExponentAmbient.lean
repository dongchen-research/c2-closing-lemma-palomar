module

public import ClosingVerification.ExponentRates

@[expose] public section
/-! The normalized tangent vector at a marked point is followed in the
fixed ambient space of the two spheres, including between returns. -/
noncomputable section
open MeasureTheory Function Filter Set
open scoped Topology ContDiff
namespace Closing.Fold.Exponent
open Global Local Local.Escape Angular
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false

variable [des : Closing.Design] [fig : Closing.OvalData]

def ambient (r : Rates) (ρ t : ℝ) (g : Global.Diff) (z v : Ends) (n : ℕ) :=
  ‖fderiv ℝ (embed ∘ g^[n] ∘ encode r ρ t) z v‖

def AmbientZero (r : Rates) (ρ t : ℝ) (g : Global.Diff) (z v : Ends) : Prop :=
  ZeroRate (ambient r ρ t g z v) ∧ ZeroRate (ambient r ρ t (reverseDiff g) z v)

variable {r : Rates} {ρ t : ℝ} {g : Global.Diff} {z v : Ends} {K : Set Ends}

private theorem radial_bound (g : Global.Diff) :
    ∃ C : ℝ, ∀ x : M, ‖fderiv ℝ (radial g) (embed x)‖ ≤ C := by
  have he : Continuous embed := by unfold embed; fun_prop
  have hh : ContinuousOn (fderiv ℝ (radial g)) (embed '' (univ : Set M)) := by
    rintro _ ⟨x,_,rfl⟩
    exact ((g.forward x).continuousAt_fderiv (by decide)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_univ.image he).exists_bound_of_continuousOn hh
  exact ⟨C,fun x => hC _ (mem_image_of_mem embed (mem_univ x))⟩

private theorem norm_comp {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : V} {f : V → E} {h : E → F} {g : V → F} {C : ℝ}
    (he : g =ᶠ[𝓝 x] h ∘ f) (hh : DifferentiableAt ℝ h (f x)) (hf : DifferentiableAt ℝ f x)
    (hb : ‖fderiv ℝ h (f x)‖ ≤ C) (v : V) :
    ‖fderiv ℝ g x v‖ ≤ C * ‖fderiv ℝ f x v‖ := by
  rw [he.fderiv_eq,fderiv_comp x hh hf,ContinuousLinearMap.comp_apply]
  exact ((fderiv ℝ h _).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem ambient_step_uniform (g : Global.Diff) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (z v : Ends) (n : ℕ), Within C (ambient r ρ t g z v n) (ambient r ρ t g z v (n+1)) := by
  obtain ⟨C,hC⟩ := radial_bound g
  obtain ⟨D,hD⟩ := radial_bound (reverseDiff g)
  refine ⟨max 1 (max C D), le_max_left _ _,fun z v n => ⟨?_,?_⟩⟩
  · have he : embed ∘ g^[n] ∘ encode r ρ t =
        radial (reverseDiff g) ∘ embed ∘ g^[n+1] ∘ encode r ρ t := by
      funext x
      simp only [Function.comp_apply,iterate_succ_apply',radial_embed]
      exact congrArg embed (g.homeo.symm_apply_apply _).symm
    exact norm_comp (Eventually.of_forall (congrFun he))
      ((g.inverse _).differentiableAt (by decide))
      ((iterate_smooth r ρ t g (n+1)).differentiable (by decide) z)
      ((hD _).trans ((le_max_right C D).trans (le_max_right _ _))) v
  · have he : embed ∘ g^[n+1] ∘ encode r ρ t =
        radial g ∘ embed ∘ g^[n] ∘ encode r ρ t := by
      funext x
      simp only [Function.comp_apply,iterate_succ_apply',radial_embed]
    exact norm_comp (Eventually.of_forall (congrFun he))
      ((g.forward _).differentiableAt (by decide))
      ((iterate_smooth r ρ t g n).differentiable (by decide) z)
      ((hC _).trans ((le_max_left C D).trans (le_max_right _ _))) v

/-- Uniform change of norm on the compact marked chart. -/
theorem ambient_compare (hρ : ρ ≠ 0) (ht : t ≠ 0) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Global.Diff) (z v : Ends) (n : ℕ),
      g^[n] (encode r ρ t z) ∈ encode r ρ t '' K →
      Within C ‖fderiv ℝ (coord r ρ t g n) z v‖ (ambient r ρ t g z v n) := by
  let E := embed ∘ encode r ρ t
  let H := unreadMark r ρ t ∘ recover true ∘ retract
  have he : ContDiff ℝ 2 E :=
    ((chart_smooth true).comp (read_smooth r ρ t)).of_le (by decide)
  have hh (x : M) (hx : x ∈ north) : ContDiffAt ℝ 2 H (embed x) := by
    exact ((unread_smooth r ρ t).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _
      ((recover_smooth true hx).of_le (by decide))
  have hC : ContinuousOn (fderiv ℝ H) (E '' K) := by
    rintro _ ⟨x,_,rfl⟩
    exact ((hh _ (encode_north _ _ _ x)).continuousAt_fderiv (by decide)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hK.image he.continuous).exists_bound_of_continuousOn hC
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn (he.continuous_fderiv (by decide)).continuousOn
  refine ⟨max 1 (max C D),one_pos.trans_le (le_max_left _ _),?_⟩
  rintro f z v n ⟨u,hu,heq⟩
  have hn : f^[n] (encode r ρ t z) ∈ north := heq ▸ encode_north r ρ t u
  have hcoord : coord r ρ t f n z = u := by
    simp only [coord,Function.comp_apply,← heq,decode_encode hρ ht]
  let W := embed ∘ f^[n] ∘ encode r ρ t
  constructor
  · have h : coord r ρ t f n = H ∘ W := by
      funext x
      simp only [coord,decode,H,W,Function.comp_apply,retract_embed]
    apply norm_comp (Eventually.of_forall (congrFun h))
      ((hh _ hn).differentiableAt (by decide))
      ((iterate_smooth r ρ t f n).differentiable (by decide) z) _ v
    apply le_trans _ ((le_max_left C D).trans (le_max_right _ _))
    exact hC _ ⟨u,hu,congrArg embed heq⟩
  · have h : W =ᶠ[𝓝 z] E ∘ coord r ρ t f n := by
      have hc : Continuous (f^[n] ∘ encode r ρ t) :=
        (f.homeo.continuous.iterate _).comp (encode_cont _ _ _)
      filter_upwards [hc.continuousAt (open_north.mem_nhds hn)] with x hx
      exact congrArg embed (encode_decode hρ ht hx).symm
    apply norm_comp h (he.differentiable (by decide) _)
      ((coord_smooth (g := f) hn).differentiableAt (by decide)) _ v
    rw [hcoord]
    exact (hD u hu).trans ((le_max_right C D).trans (le_max_right _ _))

theorem ambient_pos (hρ : ρ ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0) (n : ℕ) :
    0 < ambient r ρ t g z v n := by
  induction n with
  | zero =>
    obtain ⟨C,_,hC⟩ := ambient_compare (r := r) hρ ht (isCompact_singleton (x := z))
    have h := (hC g z v 0 (mem_image_of_mem _ (mem_singleton z))).1
    have he : coord r ρ t g 0 = id := funext fun x => decode_encode hρ ht x
    rw [he,fderiv_id] at h
    have h' : 0 < C * ambient r ρ t g z v 0 := (norm_pos_iff.mpr hv).trans_le h
    exact lt_of_le_of_ne (norm_nonneg _) (fun he => by rw [← he,mul_zero] at h'; exact (lt_irrefl _ h'))
  | succ n ih =>
    obtain ⟨C,_,hC⟩ := ambient_step_uniform (r := r) (ρ := ρ) (t := t) g
    have h := ih.trans_le (hC z v n).1
    exact lt_of_le_of_ne (norm_nonneg _) (fun he => by rw [← he,mul_zero] at h; exact (lt_irrefl _ h))

private theorem ambient_zero {x : M} {P : ℕ → Prop} {B : ℝ → ℝ}
    (hρ : ρ ≠ 0) (ht : t ≠ 0) (hK : IsCompact K)
    (hx : x ∈ encode r ρ t '' K) (hv : ‖v‖ = 1) (hp : Nonlacunary P)
    (hmark : ∀ n : ℕ, P n → g^[n] x ∈ encode r ρ t '' K ∧
      ∀ α : ℝ, 1 < α → Within (B α * α^n) ‖v‖
        ‖fderiv ℝ (coord r ρ t g n) (decode r ρ t x) v‖) :
    ZeroRate (ambient r ρ t g (decode r ρ t x) v) := by
  obtain ⟨z,_,rfl⟩ := hx
  rw [decode_encode hρ ht] at hmark ⊢
  obtain ⟨C,_,hC⟩ := ambient_step_uniform (r := r) (ρ := ρ) (t := t) g
  obtain ⟨D,hD,hcomp⟩ := ambient_compare (r := r) hρ ht hK
  apply nonlacunary_zero hp (ambient_pos hρ ht (norm_ne_zero_iff.mp (by rw [hv]; norm_num))) (hC z v)
  intro α ha
  refine ⟨B α * D,fun k hk => ?_⟩
  have h := (hmark k hk).2 α ha
  rw [hv] at h
  have hpos := one_pos.trans_le h.1
  have hnn := le_of_lt (pos_of_mul_pos_left hpos (norm_nonneg _))
  rw [mul_right_comm (B α) D]
  exact h.trans (hcomp g z v k (hmark k hk).1) hnn hD.le

theorem AmbientZero.smul (hv : AmbientZero r ρ t g z v) {a : ℝ} (ha : a ≠ 0) :
    AmbientZero r ρ t g z (a • v) := by
  have h (f : Global.Diff) : ambient r ρ t f z (a • v) =
      fun n => ‖a‖ * ambient r ρ t f z v n := by
    funext n
    rw [ambient,ambient,map_smul,norm_smul]
  unfold AmbientZero
  rw [h,h]
  exact ⟨hv.1.scale (norm_pos_iff.mpr ha),hv.2.scale (norm_pos_iff.mpr ha)⟩

variable {p : Tagged} {B : ℝ → ℝ}

theorem Central.ambient_unique
    (hc : Central g.homeo (encode r ρ t '' K) (decode r ρ t)
      (fun n z => fderiv ℝ (coord r ρ t g n) z)
      (fun n z => fderiv ℝ (coord r ρ t (reverseDiff g) n) z) B p v)
    (hρ : ρ ≠ 0) (ht : t ≠ 0) (hK : IsCompact K)
    (hF : Nonlacunary (fun n => p.2 n = true))
    (hR : Nonlacunary (fun n => p.2 (-(n : ℤ)) = true)) :
    v.1 ≠ 0 ∧ ∀ u, AmbientZero r ρ t g (decode r ρ t p.1) u ↔ u ≠ 0 ∧ ∃ a : ℝ, u = a • v := by
  obtain ⟨hv,hline⟩ := hc.unique_line ⟨hF.frequent,hR.frequent⟩
  have hz : AmbientZero r ρ t g (decode r ρ t p.1) v := by
    constructor
    · apply ambient_zero (B := B) hρ ht hK hc.2.1 hc.2.2.1 hF
      intro n hn
      exact ⟨(hc.2.2.2.1 n hn).1,(hc.2.2.2.1 n hn).2.2.2⟩
    · apply ambient_zero (B := B) hρ ht hK hc.2.1 hc.2.2.1 hR
      intro n hn
      exact ⟨(hc.2.2.2.2 n hn).1,(hc.2.2.2.2 n hn).2.2.2⟩
  refine ⟨hv,fun u => ⟨fun hu => ⟨?_,(hline u).mp ?_⟩,?_⟩⟩
  · intro he
    have hp := hu.1.1 0
    simp [he,ambient] at hp
  · intro α ha
    obtain ⟨A,hA⟩ := hu.1.upper ha
    obtain ⟨D,hD⟩ := hu.2.upper ha
    obtain ⟨C,hC,hcomp⟩ := ambient_compare (r := r) hρ ht hK
    have he : encode r ρ t (decode r ρ t p.1) = p.1 := by
      obtain ⟨z,_,he⟩ := hc.2.1
      rw [← he,decode_encode hρ ht]
    refine ⟨C * max A D,?_,?_⟩
    · intro n hn
      have hm := hcomp g (decode r ρ t p.1) u n (by rw [he]; exact (hc.2.2.2.1 n hn).1)
      rw [mul_assoc]
      exact hm.1.trans (mul_le_mul_of_nonneg_left ((hA n).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) hC.le)
    · intro n hn
      have hm := hcomp (reverseDiff g) (decode r ρ t p.1) u n
        (by rw [he]; exact (hc.2.2.2.2 n hn).1)
      rw [mul_assoc]
      exact hm.1.trans (mul_le_mul_of_nonneg_left ((hD n).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) hC.le)
  · rintro ⟨hne,a,rfl⟩
    exact hz.smul (fun he => hne (by rw [he,zero_smul]))

#print axioms Central.ambient_unique
end Closing.Fold.Exponent

