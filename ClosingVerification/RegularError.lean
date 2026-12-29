module

public import ClosingVerification.Persistence
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import ClosingVerification.GeometryTheorem

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A uniform linear residual estimate in the vertical variables.
The correction fixes the phase, including when the nearest point of
the total zero set would have a different phase. -/
noncomputable section
open Filter Topology Set
namespace Closing.RegularError
section
variable {Z U Y : Type}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [CompleteSpace Z] [CompleteSpace U]
  {F : Z × U → Y}

def Estimate (F : Z × U → Y) (c : ℝ) (x : Z × U) : Prop :=
  c * ‖F x‖ < 1 → ∃ u, F (x.1,u) = 0 ∧ ‖x.2-u‖ ≤ c * ‖F x‖

set_option maxHeartbeats 800000 in
theorem local_bound (hF : ContDiff ℝ 1 F) (p : Z × U) (hp : F p = 0)
    (hs : Function.Surjective (fderiv ℝ (fun u => F (p.1,u)) p.2)) :
    ∃ c : ℝ, ∀ᶠ x in 𝓝 p, Estimate F c x := by
  have hd := ((hF.differentiable one_ne_zero) p).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  rw [show fderiv ℝ (fun u => F (p.1,u)) p.2 =
    fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ Z U from hd.fderiv] at hs
  obtain ⟨r,hr⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hs
  let B := ContinuousLinearMap.inr ℝ Z U ∘L r
  let H (v : ((Z × U) × Y) × Y) := F (v.1.1 + B v.2) - v.1.2
  have hH : ContDiffAt ℝ 1 H ((p,0),0) :=
    ((hF.comp ((contDiff_fst.comp contDiff_fst).add
      (B.contDiff.comp contDiff_snd))).sub (contDiff_snd.comp contDiff_fst)).contDiffAt
  have h0 : H ((p,0),0) = 0 := by simp [H,hp]
  have hinv : (fderiv ℝ H ((p,0),0) ∘L ContinuousLinearMap.inr ℝ ((Z × U) × Y) Y).IsInvertible := by
    have h₁ := (hH.differentiableAt one_ne_zero).hasFDerivAt.comp (0:Y)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (p,(0:Y)) (0:Y))
    have hB : HasFDerivAt (fun v : Y => p + B v) B 0 := B.hasFDerivAt.const_add p
    have h₂ := (((hF.differentiable one_ne_zero) (p + B 0)).hasFDerivAt.comp (0:Y) hB).sub_const 0
    rw [h₁.unique h₂, map_zero, add_zero]
    have he : fderiv ℝ F p ∘L B = ContinuousLinearMap.id ℝ Y := ContinuousLinearMap.ext hr
    exact ⟨ContinuousLinearEquiv.refl ℝ Y, he.symm⟩
  let g := hH.implicitFunction one_ne_zero hinv
  have hsol : ∀ᶠ x in 𝓝 (p,(0:Y)), H (x,g x) = 0 := by
    simpa only [h0] using hH.eventually_apply_implicitFunction one_ne_zero hinv
  have huniq : ∀ᶠ v in 𝓝 ((p,(0:Y)),(0:Y)), H v = 0 ↔ g v.1 = v.2 := by
    simpa only [h0] using hH.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv
  obtain ⟨k,t,ht,hl⟩ := (hH.contDiffAt_implicitFunction one_ne_zero hinv).exists_lipschitzOnWith
  have ha : Tendsto (fun x => (x,(0:Y))) (𝓝 p) (𝓝 (p,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hb : Tendsto (fun x => (x,F x)) (𝓝 p) (𝓝 (p,0)) := by
    have hf : Tendsto F (𝓝 p) (𝓝 0) := hp ▸ hF.continuous.tendsto p
    exact tendsto_id.prodMk_nhds hf
  refine ⟨‖r‖ * k,?_⟩
  filter_upwards [ha.eventually hsol,(hb.prodMk_nhds tendsto_const_nhds).eventually huniq,
    ha ht,hb ht] with x hx hu h₁ h₂
  intro _
  have hz : g (x,F x) = 0 := hu.mp (by simp [H])
  have hk : ‖g (x,0)‖ ≤ k * ‖F x‖ := by
    have d : dist (g (x,0)) (g (x,F x)) ≤ k * dist (x,(0:Y)) (x,F x) :=
      hl.dist_le_mul _ h₁ _ h₂
    simpa [hz,Prod.dist_eq] using d
  refine ⟨x.2 + r (g (x,0)),?_,?_⟩
  · simpa [H,B,Prod.mk_add_mk,Prod.add_def] using hx
  · rw [show x.2 - (x.2 + r (g (x,0))) = - r (g (x,0)) by abel, norm_neg,mul_assoc]
    exact (r.le_opNorm _).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg _))

theorem uniform (hF : ContDiff ℝ 1 F) {K : Set (Z × U)} (hk : IsCompact K)
    (hr : ∀ p ∈ K, F p = 0 →
      Function.Surjective (fderiv ℝ (fun u => F (p.1,u)) p.2)) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ x ∈ K, Estimate F c x := by
  have mono {c d : ℝ} (h : c ≤ d) {x : Z × U} (hx : Estimate F c x) :
      Estimate F d x := by
    have he := mul_le_mul_of_nonneg_right h (norm_nonneg (F x))
    intro h'
    obtain ⟨v,hv,hb⟩ := hx (he.trans_lt h')
    exact ⟨v,hv,hb.trans he⟩
  let V (c : ℝ) := interior {x | Estimate F c x}
  have hv : K ⊆ ⋃ c : ℝ, V c := by
    intro x hx
    apply mem_iUnion.mpr
    by_cases he : F x = 0
    · obtain ⟨c,h⟩ := local_bound hF x he (hr x hx he)
      exact ⟨c,mem_interior_iff_mem_nhds.mpr h⟩
    have hn := norm_pos_iff.mpr he
    let c : ℝ := 2 / ‖F x‖
    have h₀ : 1 < c * ‖F x‖ := by rw [show c = _ from rfl,div_mul_cancel₀ _ hn.ne']; norm_num
    refine ⟨c,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hc := (continuous_const (y := c) |>.mul hF.continuous.norm).tendsto x
    filter_upwards [hc.eventually (lt_mem_nhds h₀)] with y hy
    exact fun h => False.elim (not_lt.mpr (le_of_lt hy) h)
  have hm : Monotone V := by
    intro a b hab
    apply interior_mono
    exact fun _ hx => mono hab hx
  obtain ⟨c,hc⟩ := hk.elim_directed_cover V (fun _ => isOpen_interior) hv hm.directed_le
  exact ⟨max 1 c,le_max_left _ _,fun _ hx => mono (le_max_right _ _) (interior_subset (hc hx))⟩
end

open Concrete Homogeneous Geometry Oval
theorem oval_bound {G : V → Out} {Δ τ ρ : ℝ} (hg : Geometric Δ τ ρ G)
    (hs : ContDiff ℝ 1 G) (R : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ z : Z, ‖z‖ = 1 → ∀ u : U, ‖u‖ ≤ R →
      c * ‖G (1,z,u)‖ < 1 →
      ∃ i : Label, ∃ y ∈ component τ i, ‖u - param τ ρ z i y‖ ≤ c * ‖G (1,z,u)‖ := by
  let F (x : Z × U) := G (1,x)
  have hf : ContDiff ℝ 1 F := hs.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨c,hc,h⟩ := uniform hf
    ((isCompact_sphere (0:Z) 1).prod (isCompact_closedBall (0:U) R))
    (fun x hx => hg.rank x.1 (mem_sphere_zero_iff_norm.mp hx.1) x.2)
  refine ⟨c,hc,?_⟩
  intro z hz u hu he
  obtain ⟨w,hw,hb⟩ := h (z,u) ⟨mem_sphere_zero_iff_norm.mpr hz,by
    simpa [Metric.mem_closedBall] using hu⟩ he
  obtain ⟨i,y,hy,rfl⟩ := (hg.exact_fiber z hz w).mp hw
  exact ⟨i,y,hy,hb⟩

#print axioms local_bound
#print axioms oval_bound
end Closing.RegularError

