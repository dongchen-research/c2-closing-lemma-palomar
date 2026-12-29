module

public import ClosingVerification.MixedUniform

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The residual in the solved switch is controlled by the two
strong tails. This uses the unscaled coordinates. The estimate on
the scaled hidden variables comes afterwards. -/
noncomputable section
set_option maxHeartbeats 1800000
open Filter Topology Set Metric
open scoped NNReal ContDiff
namespace Closing.Mixed
open Center Local Global Angular
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}

namespace Solution
variable (c : Solution a p C)

def insert (r : ℝ) (x : V × Y) : Model := (Local.physical r x.1,x.2)
theorem insert_zero (r : ℝ) : insert r 0 = 0 := atZero_zero r

def full (g : Global.Diff) (x : V × Y) : Y := (C.read g (c.u g (insert (s^4) x))).1.2.2.2

theorem full_joint : Joint c.full (nominal a p,0) := by
  let L : Model → Y := fun x => x.1.2.2.2
  have hL : ContDiff ℝ 2 L := by unfold L; fun_prop
  have hi : ContDiff ℝ ∞ (insert (s^4)) := ((smooth_physical _).comp contDiff_fst).prodMk contDiff_snd
  have h₀ : Joint (fun _ : Global.Diff => insert (s^4)) (nominal a p,0) :=
    Joint.const (hi.contDiffAt.of_le (by decide))
  have h₁ : Joint c.u (nominal a p,insert (s^4) 0) := by rw [insert_zero]; exact c.joint
  have h₂ : Joint C.read (nominal a p,c.u (nominal a p) (insert (s^4) 0)) := by
    rw [insert_zero,c.branch.self_of_nhds,id]
    exact read_joint a p C
  have h₃ : Joint (fun _ : Global.Diff => L)
      (nominal a p,C.read (nominal a p) (c.u (nominal a p) (insert (s^4) 0))) :=
    Joint.const hL.contDiffAt
  exact ((h₀.comp h₁).comp h₂).comp h₃

theorem full_nominal :
    c.full (nominal a p) =ᶠ[𝓝 0] fun x => d.system.G x.1 - x.2 := by
  have hi : ContDiff ℝ ∞ (insert (s^4)) := ((smooth_physical _).comp contDiff_fst).prodMk contDiff_snd
  have ht : Tendsto (insert (s^4)) (𝓝 0) (𝓝 0) := by
    simpa only [insert_zero] using hi.continuous.tendsto 0
  filter_upwards [ht.eventually c.branch,ht.eventually (frame_step a p C)] with x h k
  unfold full
  rw [h,id,k,step_eq]
  change Gph d.B (s^4) (Local.physical (s^4) x.1) - x.2 = _
  rw [Gph,inverse_physical (by linarith [a.scale.shift])]
  rfl

theorem full_derivative :
    ‖fderiv ℝ (c.full (nominal a p)) 0‖ ≤ 1 := by
  have hg : HasFDerivAt d.system.G (0 : V →L[ℝ] Y) (Prod.fst (0:V × Y)) := by
    have hg' := d.system.derivative d.symm (0:V)
    rw [map_zero] at hg'
    exact hg'
  have hf : HasFDerivAt (fun x : V × Y => d.system.G x.1 - x.2)
      (-(ContinuousLinearMap.snd ℝ V Y)) 0 := by
    simpa only [ContinuousLinearMap.zero_comp,zero_sub,Function.comp_def,Pi.sub_def]
      using! (hg.comp (f := @Prod.fst V Y) (0 : V × Y) hasFDerivAt_fst).sub
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : V × Y)))
  rw [c.full_nominal.fderiv_eq,hf.fderiv,norm_neg]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    change ‖x.2‖ ≤ 1*‖x‖
    rw [one_mul,Prod.norm_def]
    exact le_max_right _ _

theorem lip {E F P : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → E → F} {q : P}
    (h : Joint f (q,0)) (hb : ‖fderiv ℝ (f q) 0‖ ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ g in 𝓝 q, ∀ x ∈ closedBall (0 : E) ρ, ∀ y ∈ closedBall (0 : E) ρ,
      ‖f g x - f g y‖ ≤ 2 * ‖x-y‖ := by
  have hv : ∀ᶠ z : P × E in 𝓝 (q,0), ‖fderiv ℝ (f z.1) z.2‖ < 2 :=
    h.first.norm.eventually (gt_mem_nhds (hb.trans_lt (by norm_num)))
  obtain ⟨W,hw,U,hu,hh⟩ := mem_nhds_prod_iff.mp (h.smooth.and hv)
  obtain ⟨ρ,hρ,hb'⟩ := nhds_basis_closedBall.mem_iff.mp hu
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hw] with g hg
  have hd (x : E) (hx : x ∈ closedBall 0 ρ) :
      ContDiffAt ℝ 2 (f g) x ∧ ‖fderiv ℝ (f g) x‖ < 2 :=
    hh (show (g,x) ∈ W ×ˢ U from ⟨hg,hb' hx⟩)
  have hl : LipschitzOnWith 2 (f g) (closedBall 0 ρ) :=
    (convex_closedBall _ _).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx => first_diff (hd x hx).1) (fun x hx => by exact_mod_cast (hd x hx).2.le)
  intro x hx y hy
  simpa using hl.norm_sub_le hx hy

set_option maxHeartbeats 1200000 in
theorem residual :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ g in 𝓝 (nominal a p), ∀ (x : V) (y : Y), ‖(x,y)‖ ≤ ρ →
      ‖measure C (s^4) c.u g x‖ ≤ ‖c.full g (x,y)‖ + 2*‖y‖ := by
  obtain ⟨ρ,hρ,hb⟩ := lip c.full_joint c.full_derivative
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hb] with g hl
  intro x y hx
  have h₁ : (x,y) ∈ closedBall (0 : V × Y) ρ := by rwa [mem_closedBall,dist_zero_right]
  have h₂ : (x,0) ∈ closedBall (0 : V × Y) ρ := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact (le_max_left _ ‖y‖).trans hx
  have h₃ := hl _ h₂ _ h₁
  have he : ‖(x,(0 : Y))-(x,y)‖ = ‖y‖ := by simp [Prod.norm_def]
  rw [he] at h₃
  change ‖c.full g (x,0)‖ ≤ _
  linarith [norm_le_norm_sub_add (c.full g (x,0)) (c.full g (x,y))]
end Solution
#print axioms Solution.residual
end Closing.Mixed
