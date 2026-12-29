module

public import ClosingVerification.NominalRows

@[expose] public section
/-! Uniform comparison of scalar tangent coordinates across a complete link. -/
noncomputable section
namespace Closing.Fold.Exponent
open Local Angular LinkRound Nominal Tuning Nominal.RoundBox
open Filter Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {n : ℕ} {x y z e : Ends} {j : Fin 4} {p : Rect s}

private theorem slope_aux {r η M : ℝ} {f : Ends → ℝ}
    {L : Ends → Right} {B : Ends → Left} (hc : RoundBox.Control f L B r η M j)
    (hme : M*r^2 ≤ 1/10) (hz : z ∈ RoundBox.box r j)
    (hb : ‖fderiv ℝ f (z.1,0) (1,0)-1‖ ≤ 1/10) :
    ‖fderiv ℝ f z e - e.1‖ ≤ 1/4*‖e‖ := by
  let u : Ends := (z.1,0)
  have hu : u ∈ RoundBox.box r j := ⟨hz.1,by simp [u]⟩
  have hdiff (v : Ends) (hv : v ∈ RoundBox.box r j) : DifferentiableAt ℝ (fderiv ℝ f) v :=
    ((hc.smooth _ hv).1.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hD := (box_convex r j).norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun v hv => (hc.second _ hv).1) hu hz
  have hd : ‖z-u‖ ≤ 1 := by
    change max ‖z.1-z.1‖ ‖z.2-0‖ ≤ _
    rw [sub_self,norm_zero,sub_zero,max_eq_right (norm_nonneg _)]
    exact hz.2
  have hd' : ‖fderiv ℝ f z - fderiv ℝ f u‖ ≤ 1/10 :=
    hD.trans ((mul_le_mul hme hd (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  have h₁ : ‖fderiv ℝ f z e - fderiv ℝ f u e‖ ≤ 1/10 * ‖e‖ :=
    ((fderiv ℝ f z - fderiv ℝ f u).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right hd' (norm_nonneg _))
  have h₂ : ‖fderiv ℝ f u (0,e.2)‖ ≤ 1/256 * ‖e.2‖ := by
    have hq : HasFDerivAt (fun v : Left × Right => f (z.1,v))
        ((fderiv ℝ f u).comp ((0 : Left × Right →L[ℝ] ℝ).prod
          (ContinuousLinearMap.id ℝ (Left × Right)))) 0 :=
      ((hc.smooth u hu).1.differentiableAt (by decide)).hasFDerivAt.comp _
        ((hasFDerivAt_const z.1 _).prodMk (hasFDerivAt_id _))
    have hf := hq.le_of_lip' (show (0:ℝ) ≤ 1/256 by norm_num)
    have hg : ∀ᶠ v : Left × Right in 𝓝 0,
        ‖f (z.1,v) - f (z.1,0)‖ ≤ 1/256 * ‖v-0‖ := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : Left × Right) zero_lt_one] with v hv
      have hv' : (z.1,v) ∈ RoundBox.box r j := ⟨hz.1,by simpa [Metric.mem_closedBall] using hv⟩
      have hl := (hc.lip _ hv' _ hu).1
      simp [u,Prod.dist_eq] at hl
      rw [dist_eq_norm] at hl
      simpa using hl
    let hs := (fderiv ℝ f u).comp ((0 : Left × Right →L[ℝ] ℝ).prod
          (ContinuousLinearMap.id ℝ (Left × Right)))
    exact (hs.le_opNorm e.2).trans (mul_le_mul_of_nonneg_right (hf hg) (norm_nonneg _))
  have h₃ : ‖fderiv ℝ f u (e.1,0) - e.1‖ ≤ 1/10 * ‖e.1‖ := by
    rw [show ((e.1,0) : Ends) = e.1 • ((1,0) : Ends) by simp, map_smul,
        show e.1 • fderiv ℝ f u (1,0) - e.1 = e.1 • (fderiv ℝ f u (1,0)-1) by simp [mul_sub],
        norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have he₁ : ‖e.1‖ ≤ ‖e‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have he₂ : ‖e.2‖ ≤ ‖e‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hh : fderiv ℝ f z e - e.1 =
      (fderiv ℝ f z e - fderiv ℝ f u e) +
        ((fderiv ℝ f u (e.1,0) - e.1) + fderiv ℝ f u (0,e.2)) := by
    have hadd := (fderiv ℝ f u).map_add ((e.1,0) : Ends) (0,e.2)
    rw [show ((e.1,0) : Ends)+(0,e.2) = e by simp] at hadd
    linarith only [hadd]
  rw [hh]
  exact (norm_add_le _ _).trans ((add_le_add h₁ ((norm_add_le _ _).trans (add_le_add h₃ h₂))).trans
    (by linarith [norm_nonneg e]))

theorem slope (u : Rows.Plan m) (h : u.InBox p) (hz : z ∈ RoundBox.box (s^4) j) (e : Ends) :
    ‖fderiv ℝ (u.state p.val n).F z e - e.1‖ ≤ 1/4*‖e‖ := by
  have g := (u.all_good h n).2 j
  let X := u.state p.val n
  have hc : RoundBox.Control X.F X.L X.R (s^4) u.η u.H j := g.old j
  apply slope_aux hc g.sizes.scalar hz
  let v : Ends := (z.1,0)
  have hv : v ∈ RoundBox.box (s^4) j := ⟨hz.1,by simp [v]⟩
  have h₁ := (g.row.round.tangent z.1 (box_mem g.row.round.small.rpos hz)).2
  have h₂ : |deriv X.disp 0| ≤ 100*s^10 :=
    abs_le.mpr ⟨g.row.round.box.1.2,g.row.round.box.2.2⟩
  have h₃ := slice_deriv (hc.smooth _ hv).1
  have he : deriv X.disp z.1 = fderiv ℝ X.F v (1,0)-1 :=
    (h₃.sub (hasDerivAt_id' z.1)).deriv
  change |deriv X.disp z.1 - deriv X.disp 0| ≤ s^10 at h₁
  rw [he] at h₁
  rw [Real.norm_eq_abs]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [g.row.round.small.bound]

theorem link_bound (u : Rows.Plan m) (h : u.InBox p) (hz : z ∈ RoundBox.box (s^4) j)
    (hx : ‖x‖ = ‖x.1‖) (hy : ‖y‖ = ‖y.1‖)
    (ha : x.1 = (s^4)^n * e.1)
    (hb : (1+p.val.2)*y.1 = (s^4)^n * fderiv ℝ (u.state p.val n).F z e)
    (hs : (s^4)^n * ‖e.2.1‖ ≤ ‖x‖) (ht : (s^4)^n * ‖e.2.2‖ ≤ ‖y‖) :
    ‖x‖ ≤ 8*‖y‖ ∧ ‖y‖ ≤ 8*‖x‖ := by
  have hp := pow_pos (pow_pos m.scale.pos 4) n
  have hz₁ : 1/2 ≤ 1+p.val.2 := by
    have h₁ : -(100*s^10) ≤ p.val.2 := p.property.1.2
    linarith [((u.all_good h n).2 j).row.round.small.bound]
  have hz₂ : 1+p.val.2 ≤ 2 := by
    have h₂ : p.val.2 ≤ 100*s^10 := p.property.2.2
    linarith [((u.all_good h n).2 j).row.round.small.bound]
  have he : (s^4)^n * ‖e‖ ≤ ‖x‖ + ‖y‖ := by
    rw [Prod.norm_def,Prod.norm_def,mul_max_of_nonneg _ _ hp.le,
      mul_max_of_nonneg _ _ hp.le,max_le_iff,max_le_iff]
    have hs₁ : (s^4)^n * ‖e.1‖ = ‖x‖ := by
      rw [hx,ha,norm_mul,Real.norm_eq_abs ((s^4)^n),abs_of_pos hp]
    exact ⟨hs₁.le.trans (le_add_of_nonneg_right (norm_nonneg _)),
      hs.trans (le_add_of_nonneg_right (norm_nonneg _)),
      ht.trans (le_add_of_nonneg_left (norm_nonneg _))⟩
  have hle : ‖(1+p.val.2)*y.1-x.1‖ ≤ (‖x‖+‖y‖)/4 := by
    rw [hb,ha,←mul_sub,norm_mul,Real.norm_eq_abs ((s^4)^n),abs_of_pos hp]
    linarith only [he,mul_le_mul_of_nonneg_left (slope (n := n) u h hz e) hp.le]
  have hh := (abs_norm_sub_norm_le _ _).trans hle
  rw [norm_mul,Real.norm_eq_abs (1+p.val.2),abs_of_pos (by linarith : 0 < 1+p.val.2),
    ←hy,←hx,abs_le] at hh
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hz₂ (norm_nonneg y),norm_nonneg y],
    by linarith [mul_le_mul_of_nonneg_right hz₁ (norm_nonneg y),norm_nonneg x]⟩

#print axioms link_bound
end Closing.Fold.Exponent

