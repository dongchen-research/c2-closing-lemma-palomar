module

public import ClosingVerification.LocalShear
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A homogeneous extension through the northern affine chart and a
second smooth map on the rest of the sphere. The affine term vanishes
on a full neighborhood of the equator, where division by the first
coordinate would otherwise create a singularity. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology
namespace Closing.Local
open Global Angular

def coneWeight (D : ℝ) (x : Block) : ℝ :=
  Real.smoothTransition (2*D*(x.1/‖pack x‖)-1)

def cone (D : ℝ) (F J : Param → Block → Y) (p : Param) (x : Block) : Y :=
  coneWeight D x • (x.1 • F p (x.1⁻¹ • x)) +
    (1 - coneWeight D x) • (‖pack x‖ • J p (‖pack x‖⁻¹ • x))

variable {D : ℝ} {F J : Param → Block → Y}

theorem cone_start (D : ℝ) (hF : ∀ x z, F (x,0) z = 0) (hJ : ∀ x z, J (x,0) z = 0)
    (x : Base) (z : Block) : cone D F J (x,0) z = 0 := by
  simp [cone,hF,hJ]

theorem cone_outside {K : Set Param} (D : ℝ) (hF : ∀ p ∉ K, ∀ x, F p x = 0)
    (hJ : ∀ p ∉ K, ∀ x, J p x = 0) (p : Param) (hp : p ∉ K) (x : Block) :
    cone D F J p x = 0 := by
  simp [cone,hF p hp,hJ p hp]

theorem cone_add (D : ℝ) (F J H L : Param → Block → Y) :
    cone D (F+H) (J+L) = cone D F J + cone D H L := by
  funext p x
  simp only [cone,Pi.add_apply,smul_add]
  abel

theorem cone_smul (D : ℝ) (F J : Param → Block → Y) (c : ℝ) :
    cone D (c • F) (c • J) = c • cone D F J := by
  funext p x
  simp only [cone,Pi.smul_apply,smul_add,smul_comm c]

theorem cone_degree (D : ℝ) (F J : Param → Block → Y) (p : Param) (c : ℝ)
    (hc : 0 < c) (z : Block) : cone D F J p (c • z) = c • cone D F J p z := by
  have hw : coneWeight D (c • z) = coneWeight D z := by
    simp only [coneWeight,pack_scale,norm_smul,Real.norm_eq_abs,abs_of_pos hc,
      Prod.smul_fst,smul_eq_mul,mul_div_mul_left _ _ hc.ne']
  have hs (r : ℝ) : (c*r)⁻¹ • (c • z) = r⁻¹ • z := by
    rw [mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ hc.ne',mul_one]
  simp only [cone,hw,pack_scale,norm_smul,Real.norm_eq_abs,abs_of_pos hc,
    Prod.smul_fst,smul_eq_mul,hs,smul_add]
  rw [mul_smul,mul_smul,smul_comm c (coneWeight D z),smul_comm c (1-coneWeight D z)]

theorem cone_low (hD : 1 ≤ D) (F J : Param → Block → Y) (p : Param) (x : Block)
    (hx : x.1/‖pack x‖ ≤ 1/(2*D)) :
    cone D F J p x = ‖pack x‖ • J p (‖pack x‖⁻¹ • x) := by
  have hw : coneWeight D x = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    rw [mul_comm (2*D)]
    exact sub_nonpos.mpr ((le_div_iff₀ (by linarith : 0 < 2*D)).mp hx)
  simp [cone,hw]

theorem cone_high (hD : 1 ≤ D) (F J : Param → Block → Y) (p : Param) (x : Block)
    (hx : 1/D ≤ x.1/‖pack x‖) :
    cone D F J p x = x.1 • F p (x.1⁻¹ • x) := by
  have hw : coneWeight D x = 1 := by
    apply Real.smoothTransition.one_of_one_le
    linarith [(div_le_iff₀ (by linarith : 0 < D)).mp hx]
  simp [cone,hw]

theorem cone_pack_ne {x : Block} (hx : x ≠ 0) : pack x ≠ 0 := by
  intro h
  apply hx
  rw [← unpack_pack x,h]
  rfl

theorem cone_eq (hD : 1 ≤ D) (F J : Param → Block → Y) (p : Param) (x : Block)
    (hx : x.1 = 1) (hn : ‖pack x‖ ≤ D) : cone D F J p x = F p x := by
  have hp : 0 < ‖pack x‖ := norm_pos_iff.mpr (cone_pack_ne (by
    intro he; rw [he] at hx; exact zero_ne_one hx))
  have ht : 1/D ≤ x.1/‖pack x‖ := by
    rw [hx]
    exact one_div_le_one_div_of_le hp hn
  simp [cone_high hD F J p x ht,hx]

theorem cone_smooth (hD : 1 ≤ D)
    (hF : ContDiff ℝ ∞ (fun a : Param × Block => F a.1 a.2))
    (hJ : ContDiff ℝ ∞ (fun a : Param × Block => J a.1 a.2))
    (p : Param) (x : Block) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun a : Param × Block => cone D F J a.1 a.2) (p,x) := by
  have hp := cone_pack_ne hx
  have hs : ContDiffAt ℝ ∞ (fun a : Param × Block => a.2) (p,x) := contDiffAt_snd
  have ht : ContDiffAt ℝ ∞ (fun a : Param × Block => a.2.1) (p,x) := hs.fst
  have h₁ : ContDiffAt ℝ ∞ (fun a : Param × Block => a.1) (p,x) := contDiffAt_fst
  have hn : ContDiffAt ℝ ∞ (fun a : Param × Block => ‖pack a.2‖) (p,x) :=
    (smooth_pack.contDiffAt.comp (p,x) hs).norm ℝ hp
  have hni := hn.inv (norm_ne_zero_iff.mpr hp)
  have hbase : ContDiffAt ℝ ∞
      (fun a : Param × Block => ‖pack a.2‖ • J a.1 (‖pack a.2‖⁻¹ • a.2)) (p,x) :=
    hn.smul (hJ.contDiffAt.comp (p,x) (h₁.prodMk (hni.smul hs)))
  have hd : ContDiffAt ℝ ∞ (fun a : Param × Block => a.2.1/‖pack a.2‖) (p,x) :=
    ht.div hn (norm_ne_zero_iff.mpr hp)
  by_cases hz : x.1 = 0
  · have hl : x.1 / ‖pack x‖ < 1/(2*D) := by
      rw [hz,zero_div]
      have hpos : 0 < D := by linarith
      positivity
    refine hbase.congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hl)] with a ha
    exact cone_low hD F J a.1 a.2 (le_of_lt ha)
  have htop : ContDiffAt ℝ ∞
      (fun a : Param × Block => a.2.1 • F a.1 (a.2.1⁻¹ • a.2)) (p,x) :=
    ht.smul (hF.contDiffAt.comp (p,x) (h₁.prodMk ((ht.inv hz).smul hs)))
  have hw : ContDiffAt ℝ ∞ (fun a : Param × Block => coneWeight D a.2) (p,x) :=
    Real.smoothTransition.contDiffAt.comp (p,x)
      (((contDiffAt_const (c := 2*D)).mul hd).sub contDiffAt_const)
  exact (hw.smul htop).add ((contDiffAt_const.sub hw).smul hbase)

#print axioms cone_degree
#print axioms cone_eq
#print axioms cone_smooth
end Closing.Local
