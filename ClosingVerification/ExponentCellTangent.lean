module

public import ClosingVerification.ExponentChartsCell

@[expose] public section
noncomputable section
namespace Closing.Fold.Exponent
open Local Global Angular Nominal Tuning LinkRound
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false
variable [des : Closing.Design] [fig : Closing.OvalData]
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K}

theorem cross_conversion (u : Rows.Plan m) (p : Rect s) (X : Rows.State)
    (n : ℕ) (i : Fin 3) (g : Arguments → Ends) {z : Arguments}
    (hg : DifferentiableAt ℝ g z) (v : Arguments) :
    Cross (s^4) u.t (1+p.val.2) n
      (fderiv ℝ (initial u p X n i g) z v)
      (fderiv ℝ (terminal u X n i g) z v) v (fderiv ℝ g z v) := by
  have hid := hasFDerivAt_id (𝕜 := ℝ) z
  have hl := (hid.snd.fst.const_smul (u.radius n)).const_add
    (((1,0) : Left) + X.DR i.castSucc)
  have hr := (hid.snd.snd.const_smul (u.radius n)).const_add
    (((e,0) : Right) + X.DL i.succ)
  have ha := (((hid.fst.const_sub (1:ℝ)).const_smul ((s^4)^n)).const_sub
    (1-p.val.1)).const_smul (1+p.val.2)⁻¹
  have hb := ((hl.fst.sub_const (1:ℝ)).const_smul (m.r.σ*u.t)⁻¹).prodMk
    (hl.snd.const_smul (m.r.lam*u.t)⁻¹)
  have hc := hg.hasFDerivAt.snd.snd.const_smul (u.t^n)
  have hg' := (ha.prodMk (hb.prodMk hc)).fderiv
  let F : Arguments → Ends := fun w =>
    let D := u.DR X n i.castSucc w.2.1
    ((1+p.val.2)⁻¹ * (1-p.val.1-(s^4)^n*(1-w.1)),
     ((m.r.σ*u.t)⁻¹ * (D.1-1), (m.r.lam*u.t)⁻¹ • D.2), u.t^n • (g w).2.2)
  have hh : initial u p X n i g = F := by
    funext a
    simp only [initial,F,div_eq_inv_mul]
  have hi : fderiv ℝ F z = _ := hg'
  have hd := hg.hasFDerivAt.fst.const_smul ((s^4)^n)
  have he := hg.hasFDerivAt.snd.fst.const_smul (u.t^n)
  have hf := ((hr.fst.sub_const e).const_smul (m.r.σ*u.t)⁻¹).prodMk
    (hr.snd.const_smul (m.r.lam*u.t)⁻¹)
  have hj : fderiv ℝ (terminal u X n i g) z = _ := (hd.prodMk (he.prodMk hf)).fderiv
  have h₁ := (rectangle m.scale p).1
  have h₂ := mul_pos m.r.hσ u.tpos
  have h₃ := mul_pos m.r.hl u.tpos
  rw [hh,hi,hj]
  apply Cross.of_scales u
  · change (s^4)^n * v.1 = (1+p.val.2)*((1+p.val.2)⁻¹*(-((s^4)^n*(-v.1))))
    rw [mul_inv_cancel_left₀ h₁.ne']
    ring
  · apply Prod.ext
    · change _ = (m.r.σ*u.t) • ((m.r.σ*u.t)⁻¹ • ((u.radius n • v.2.1).1))
      rw [smul_inv_smul₀ h₂.ne']
    · change _ = (m.r.lam*u.t) • ((m.r.lam*u.t)⁻¹ • ((u.radius n • v.2.1).2))
      rw [smul_inv_smul₀ h₃.ne']
  · apply Prod.ext
    · change _ = (m.r.σ*u.t) • ((m.r.σ*u.t)⁻¹ • ((u.radius n • v.2.2).1))
      rw [smul_inv_smul₀ h₂.ne']
    · change _ = (m.r.lam*u.t) • ((m.r.lam*u.t)⁻¹ • ((u.radius n • v.2.2).2))
      rw [smul_inv_smul₀ h₃.ne']
  · rfl
  · rfl
  · rfl

#print axioms cross_conversion
end Closing.Fold.Exponent

