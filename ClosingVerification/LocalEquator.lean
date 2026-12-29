module

public import ClosingVerification.LocalStrong

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The same large-radius test at the equator. Approach a nonzero
equatorial direction through positive heights, and let homogeneity
move every point of that ray back to the affine chart. -/
noncomputable section
open Filter Topology
namespace Closing.Local
open Angular Cutoff

theorem Shear.axis_cont (S : Shear) (p : Param) (u : ℝ × Y) (l : Y) (hu : u ≠ 0) :
    ContinuousAt (fun h : ℝ => S.g p (h,u.1,u.2,l)) 0 := by
  let a (h : ℝ) : Total := (p,pack (h,u.1,u.2,l))
  have hc : Continuous a :=
    continuous_const.prodMk (smooth_pack.continuous.comp (by fun_prop))
  have hn : (a 0).2 ≠ 0 := by
    apply cone_pack_ne
    intro he
    exact hu (Prod.ext (congrArg (fun b : Block => b.2.1) he)
      (congrArg (fun b : Block => b.2.2.1) he))
  have hf : ContinuousAt (fun h => shearTotal S.g (a h)) 0 :=
    (S.smooth _ hn).continuousAt.comp hc.continuousAt
  have he : (fun h : ℝ => S.g p (h,u.1,u.2,l)) =
      fun h => ShearDeriv.last (a h) - ShearDeriv.last (shearTotal S.g (a h)) := by
    funext h
    rw [ShearDeriv.last_shear,sub_sub_cancel]
    simp [a]
  rw [he]
  exact (ShearDeriv.last.continuous.comp hc).continuousAt.sub
    (ShearDeriv.last.continuous.continuousAt.comp hf)

theorem equatorial_expansion {S : Shear} {y R : ℝ} {z : Clock}
    (he : Expansion (onChart S y z) R) (hr : 0 < R)
    (u : ℝ × Y) (l : Y) (hl : ‖l‖ ≤ 2*‖u‖) :
    4*‖u‖ ≤ ‖S.g (base false y z,1) (0,u.1,u.2,l)‖ := by
  by_cases hu : u = 0
  · subst u; simp
  let p : Param := (base false y z,1)
  have hlim : Tendsto (fun h : ℝ => ‖S.g p (h,u.1,u.2,l)‖) (𝓝[>] 0)
      (𝓝 ‖S.g p (0,u.1,u.2,l)‖) :=
    (S.axis_cont p u l hu).norm.continuousWithinAt
  apply ge_of_tendsto hlim
  have hm : ∀ᶠ h : ℝ in 𝓝[>] 0, h < ‖u‖/R :=
    (eventually_lt_nhds (div_pos (norm_pos_iff.mpr hu) hr)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  filter_upwards [hp,hm] with h hh ht
  have hb : R ≤ ‖h⁻¹ • u‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),le_inv_mul_iff₀ hh]
    exact ((lt_div_iff₀ hr).mp ht).le
  have hl' : ‖h⁻¹ • l‖ ≤ 2*‖h⁻¹ • u‖ := by
    rw [norm_smul,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)
  have hv := he _ _ hb hl'
  have ht' : (h,u.1,u.2,l) = h • ((1,(h⁻¹ • u).1,(h⁻¹ • u).2,h⁻¹ • l) : Block) := by
    simp [Prod.smul_mk,smul_inv_smul₀ hh.ne',hh.ne']
  rw [ht',S.degree p h hh,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  apply le_trans _ (mul_le_mul_of_nonneg_left hv hh.le)
  rw [mul_left_comm h,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),
    ← mul_assoc h,mul_inv_cancel₀ hh.ne',one_mul]


/-- Strict inequalities for nonzero equatorial directions. -/
theorem equatorial_traps {S : Shear} {y R : ℝ} {z : Clock}
    (he : Expansion (onChart S y z) R) (hr : 0 < R)
    (t : ℝ) (W l : Y) (hne : (t,W) ≠ 0 ∨ l ≠ 0) :
    let L := (-(W 0),cons t (tail W))
    let U := S.g (base false y z,1) (0,t,W,l) - l
    (‖l‖ ≤ ‖(t,W)‖ → ‖L‖ < ‖U‖) ∧ (‖U‖ ≤ ‖L‖ → 2*‖(t,W)‖ < ‖l‖) := by
  dsimp only
  rw [switch_norm]
  have h (hl : ‖l‖ ≤ 2*‖(t,W)‖) : 0 < ‖(t,W)‖ := by
    rcases hne with h | h
    · exact norm_pos_iff.mpr h
    · linarith [norm_pos_iff.mpr h]
  have hh := norm_le_norm_sub_add (S.g (base false y z,1) (0,t,W,l)) l
  have hm := equatorial_expansion he hr (t,W) l
  constructor
  · intro hl
    have hl' : ‖l‖ ≤ 2*‖(t,W)‖ := by linarith [norm_nonneg l]
    linarith [hm hl',h hl']
  · intro hb
    by_contra! hl
    linarith [hm hl,h hl]

#print axioms equatorial_expansion
#print axioms equatorial_traps
end Closing.Local

