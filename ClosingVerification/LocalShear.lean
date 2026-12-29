module

public import ClosingVerification.LocalComposite
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Inversion on the punctured cone for a smooth positive homogeneous
shear. The small contraction estimate and nonsingular differential
are hypotheses here. The nonlinear term may depend on the base. -/
noncomputable section
open scoped ContDiff NNReal
open Function Set Filter Topology Metric
namespace Closing.Local
open Global Angular

abbrev Param := Base × ℝ
abbrev Total := Param × E 26
def shear (g : Param → Block → Y) (p : Param) (x : Block) : Block :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2 - g p x)
def shearTotal (g : Param → Block → Y) (z : Total) : Total :=
  (z.1,pack (shear g z.1 (unpack z.2)))

structure Shear where
  g : Param → Block → Y
  start : ∀ x z, g (x,0) z = 0
  degree : ∀ p (c : ℝ), 0 < c → ∀ z, g p (c • z) = c • g p z
  contract : ∀ p h t W l, ∃ K : ℝ≥0,
    ContractingWith K (fun u => g p (h,t,W,u) + l)
  smooth : ∀ z : Total, z.2 ≠ 0 → ContDiffAt ℝ ∞ (shearTotal g) z
  regular : ∀ z : Total, z.2 ≠ 0 → ∃ L : Total ≃L[ℝ] Total,
    HasFDerivAt (shearTotal g) (L : Total →L[ℝ] Total) z

namespace Shear
variable (S : Shear)

theorem bij (p : Param) : Bijective (shear S.g p) := by
  constructor
  · rintro ⟨h,t,W,l⟩ ⟨h',t',W',l'⟩ he
    simp only [shear,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,he⟩ := he
    obtain ⟨_,hc⟩ := S.contract p h t W (l - S.g p (h,t,W,l))
    have eq : l = l' := hc.fixedPoint_unique'
      (show S.g p (h,t,W,l) + (l - S.g p (h,t,W,l)) = l by abel)
      (show S.g p (h,t,W,l') + (l - S.g p (h,t,W,l)) = l' by rw [he]; abel)
    rw [eq]
  · rintro ⟨h,t,W,l⟩
    obtain ⟨K,hc⟩ := S.contract p h t W l
    let x := ContractingWith.fixedPoint _ hc
    have hfx : S.g p (h,t,W,x) + l = x := hc.fixedPoint_isFixedPt
    have hu : x - S.g p (h,t,W,x) = l := by
      exact sub_eq_iff_eq_add'.mpr hfx.symm
    exact ⟨(h,t,W,x),by simp [shear,hu]⟩

def F (p : Param) : E 26 ≃ E 26 :=
  let e : E 26 ≃ Block := ⟨unpack,pack,pack_unpack,unpack_pack⟩
  (e.trans (Equiv.ofBijective _ (S.bij p))).trans e.symm

theorem F_apply (p : Param) (x : E 26) : S.F p x = pack (shear S.g p (unpack x)) := rfl

theorem scale (p : Param) (c : ℝ) (hc : 0 < c) (x : E 26) :
    S.F p (c • x) = c • S.F p x := by
  rw [F_apply,F_apply,unpack_scale,← pack_scale]
  simp only [shear,S.degree p c hc,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_sub]

theorem zero (p : Param) : S.F p 0 = 0 := by
  have h := S.scale p 2 (by norm_num) 0
  rw [smul_zero,two_smul] at h
  exact (add_left_cancel (show S.F p 0 + S.F p 0 = S.F p 0 + 0 by rw [← h,add_zero]))

def total : Total ≃ Total where
  toFun z := (z.1,S.F z.1 z.2)
  invFun z := (z.1,(S.F z.1).symm z.2)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

theorem inverse_smooth (z : Total) (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ S.total.symm z := by
  let w := S.total.symm z
  have hw : w.2 ≠ 0 := by
    intro he
    apply hz
    change (S.F z.1).symm z.2 = 0 at he
    simpa [S.zero] using congrArg (S.F z.1) he
  have hf : ContDiffAt ℝ ∞ S.total w := S.smooth w hw
  obtain ⟨L,hL⟩ := S.regular w hw
  have hd : HasFDerivAt S.total (L : Total →L[ℝ] Total) w := hL
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hi := hf.to_localInverse hd hn
  have he : S.total w = z := S.total.apply_symm_apply z
  rw [← he]
  apply hi.congr_of_eventuallyEq
  filter_upwards [(hf.hasStrictFDerivAt hd hn).eventually_right_inverse] with y hy
  exact (S.total.symm_apply_eq).mpr hy.symm

theorem fiber_smooth (F : Param → E 26 ≃ E 26)
    (hf : ∀ z : Total, z.2 ≠ 0 →
      ContDiffAt ℝ ∞ (fun w : Total => (w.1,F w.1 w.2)) z)
    (h0 : ∀ p, F p 0 = 0) (U : Set Base) :
    FamilySmooth U (fun x t y => Global.unit 25 (F (x,t) y.val)) := by
  intro x _ t _ y
  let j : Base × ℝ × E 26 → Total := fun z => ((z.1,z.2.1),(Global.unit 25 z.2.2).val)
  have hj : ContDiffAt ℝ ∞ j (x,t,y.val) := by
    refine ContDiffAt.prodMk (by fun_prop) ?_
    exact (unit_smooth 25 y).comp (f := fun z : Base × ℝ × E 26 => z.2.2) (x,t,y.val)
      (show ContDiffAt ℝ ∞ (fun z : Base × ℝ × E 26 => z.2.2) (x,t,y.val) by fun_prop)
  let w := j (x,t,y.val)
  have hw : w.2 ≠ 0 := ne_zero_of_mem_unit_sphere (Global.unit 25 y.val)
  have hn : F w.1 w.2 ≠ 0 := fun he => hw ((F w.1).injective (he.trans (h0 _).symm))
  have hg := (hf w hw).snd
  exact (unit_smooth_ne hn).comp (f := fun z => F (j z).1 (j z).2) _
    (hg.comp (f := j) _ hj)

theorem inv_scale (p : Param) (c : ℝ) (hc : 0 < c) (x : E 26) :
    (S.F p).symm (c • x) = c • (S.F p).symm x := by
  apply (S.F p).injective
  rw [Equiv.apply_symm_apply,S.scale p c hc,Equiv.apply_symm_apply]

theorem norm_inv (f : E 26 ≃ E 26) (h : ∀ c : ℝ, 0 < c → ∀ x, f.symm (c • x) = c • f.symm x)
    (h0 : f 0 = 0) (y : Fiber) :
    Global.unit 25 (f.symm (Global.unit 25 (f y.val)).val) = y := by
  have hn : f y.val ≠ 0 := fun he =>
    ne_zero_of_mem_unit_sphere y (f.injective (he.trans h0.symm))
  have hp := inv_pos.mpr (norm_pos_iff.mpr hn)
  have hu : (Global.unit 25 (f y.val)).val = ‖f y.val‖⁻¹ • f y.val := by
    simp only [Global.unit,dite_eq_right hn]
  rw [hu,h _ hp,Equiv.symm_apply_apply,unit_scale _ _ hp,unit_val]

theorem inv_zero (p : Param) : (S.F p).symm 0 = 0 :=
  (S.F p).symm_apply_eq.mpr (S.zero p).symm

def sphere (p : Param) : Fiber ≃ Fiber where
  toFun y := Global.unit 25 (S.F p y.val)
  invFun y := Global.unit 25 ((S.F p).symm y.val)
  left_inv := norm_inv (S.F p) (S.inv_scale p) (S.zero p)
  right_inv := norm_inv (S.F p).symm (S.scale p) (S.inv_zero p)

def patch (C : Collar) : Patch where
  U := C.U
  K := C.K
  opened := C.opened
  compact := C.compact
  inside := C.inside
  φ x t := S.sphere (x,t)
  start := by
    intro x _
    apply Equiv.ext
    intro y
    change Global.unit 25 (S.F (x,0) y.val) = y
    have h : shear S.g (x,0) (unpack y.val) = unpack y.val := by simp [shear,S.start]
    rw [S.F_apply,h,pack_unpack,unit_val]
  fw := fiber_smooth S.F S.smooth S.zero C.U
  bw := fiber_smooth (fun p => (S.F p).symm) S.inverse_smooth S.inv_zero C.U

theorem patch_eq (C : Collar) (G : Physical → Y) (x : Model)
    (h : S.g (basePos false x,1) (rawBlock false x) =
      G (x.1.1,flip (x.1.2.1 - (16:ℝ) • e),x.1.2.2)) :
    (S.patch C).φ (basePos false x) 1 (fiberPos false x) =
      fiberPos false (shifted G x) := by
  let p := (basePos false x,(1:ℝ))
  change Global.unit 25 (S.F p (fiberPos false x).val) = _
  have hp := inv_pos.mpr (norm_pos_iff.mpr (raw_ne false x))
  rw [fiber_val,S.scale p _ hp,unit_scale _ _ hp,S.F_apply]
  change Global.unit 25 (pack (shear S.g p (unpack (pack (rawBlock false x))))) = _
  rw [unpack_pack]
  have he : shear S.g p (rawBlock false x) = rawBlock false (shifted G x) := by
    unfold shear p
    rw [h]
    rfl
  rw [he]
  rfl

#print axioms patch_eq

end Shear
end Closing.Local
