module

public import ClosingVerification.LocalShear

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Nonsingularity at every nonzero homogeneous vector follows from
contraction in the last twelve coordinates. -/
noncomputable section
open scoped ContDiff NNReal
open Function Set Filter Topology Metric
namespace Closing.Local
open Global Angular

namespace ShearDeriv

/-- The variables which the shear fixes, including its two parameters. -/
def fixed : Total →L[ℝ] Param × ℝ × ℝ × Y :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z =>
        (z.1,(unpack z.2).1,(unpack z.2).2.1,(unpack z.2).2.2.1)
      map_add' := by intro u v; rfl
      map_smul' := by intro c u; rfl }

/-- Projection to the block affected by the shear. -/
def last : Total →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (unpack z.2).2.2.2
      map_add' := by intro u v; rfl
      map_smul' := by intro c u; rfl }

theorem pack_add (x y : Block) : pack (x+y) = pack x + pack y := by
  apply Function.LeftInverse.injective (show Function.LeftInverse pack unpack from pack_unpack)
  change unpack (pack (x+y)) = unpack (pack x) + unpack (pack y)
  simp only [unpack_pack]

/-- Inclusion of the last block as a coordinate subspace. -/
def ins : Y →L[ℝ] Total :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (0,pack (0,0,0,u))
      map_add' := by
        intro u v
        apply Prod.ext
        · exact (zero_add _).symm
        · change pack (0,0,0,u+v) = pack (0,0,0,u) + pack (0,0,0,v)
          rw [← pack_add]
          simp
      map_smul' := by
        intro c u
        apply Prod.ext
        · exact (smul_zero c).symm
        · change pack (0,0,0,c • u) = c • pack (0,0,0,u)
          rw [← pack_scale]
          simp }

theorem fixed_shear (g : Param → Block → Y) : fixed ∘ shearTotal g = fixed := by
  funext z
  change (z.1,(unpack (pack (shear g z.1 (unpack z.2)))).1,(unpack (pack (shear g z.1 (unpack z.2)))).2.1,(unpack (pack (shear g z.1 (unpack z.2)))).2.2.1) =
    (z.1,(unpack z.2).1,(unpack z.2).2.1,(unpack z.2).2.2.1)
  simp only [unpack_pack,shear]

theorem last_shear (g : Param → Block → Y) (z : Total) :
    last (shearTotal g z) = last z - g z.1 (unpack z.2) := by
  change (unpack (pack (shear g z.1 (unpack z.2)))).2.2.2 = _
  rw [unpack_pack]
  rfl

theorem ins_last {v : Total} (h : fixed v = 0) : ins (last v) = v := by
  change (v.1,(unpack v.2).1,(unpack v.2).2.1,(unpack v.2).2.2.1) =
    ((0 : Param),(0 : ℝ),(0 : ℝ),(0 : Y)) at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hp,hh,ht,hW⟩ := h
  change ((0 : Param),pack (0,0,0,(unpack v.2).2.2.2)) = v
  have he : (0,0,0,(unpack v.2).2.2.2) = unpack v.2 := by
    exact Prod.ext hh.symm (Prod.ext ht.symm (Prod.ext hW.symm rfl))
  rw [← hp,he]
  change (v.1,pack (unpack v.2)) = v
  rw [pack_unpack]

def slice (z : Total) (u : Y) := z - ins (last z) + ins u

theorem slice_deriv (z : Total) : HasFDerivAt (slice z) ins (last z) := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) (z - ins (last z)) (last z)).add ins.hasFDerivAt
  rw [zero_add] at h
  exact h

theorem slice_center (z : Total) : slice z (last z) = z := by simp [slice]

theorem slice_eq (z : Total) (u : Y) :
    (slice z u).1 = z.1 ∧ unpack (slice z u).2 =
      ((unpack z.2).1,(unpack z.2).2.1,(unpack z.2).2.2.1,u) := by
  change z.1 - 0 + 0 = z.1 ∧
    unpack z.2 - unpack (pack (0,0,0,(unpack z.2).2.2.2)) + unpack (pack (0,0,0,u)) = _
  rw [unpack_pack,unpack_pack]
  generalize unpack z.2 = a
  rcases a with ⟨_,_,_,_⟩
  simp

theorem slice_function (g : Param → Block → Y) (z : Total) :
    ((fun y => last y - last (shearTotal g y)) ∘ slice z) =
      fun u => g z.1 ((unpack z.2).1,(unpack z.2).2.1,(unpack z.2).2.2.1,u) + 0 := by
  funext u
  simp only [comp_apply,last_shear,sub_sub_cancel,(slice_eq z u).1,(slice_eq z u).2,add_zero]

theorem injective (g : Param → Block → Y)
    (contract : ∀ p h t W l, ∃ K : ℝ≥0, ContractingWith K (fun u => g p (h,t,W,u) + l))
    {z : Total} {D : Total →L[ℝ] Total} (hd : HasFDerivAt (shearTotal g) D z) :
    Injective D := by
  have hf : fixed.comp D = fixed := by
    have h := fixed.hasFDerivAt.comp z hd
    rw [fixed_shear] at h
    exact h.unique fixed.hasFDerivAt
  obtain ⟨K,hK⟩ := contract z.1 (unpack z.2).1 (unpack z.2).2.1 (unpack z.2).2.2.1 0
  let B := (last - last.comp D).comp ins
  have hB : HasFDerivAt ((fun y => last y - last (shearTotal g y)) ∘ slice z) B (last z) := by
    have h := (last.hasFDerivAt.sub (last.hasFDerivAt.comp z hd))
    have hs : HasFDerivAt (fun y => last y - last (shearTotal g y))
        (last - last.comp D) (slice z (last z)) := by rw [slice_center]; exact h
    exact hs.comp _ (slice_deriv z)
  rw [slice_function] at hB
  have hb : ‖B‖ ≤ (K : ℝ) := by
    rw [← hB.fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ hK.2
  have hb' : ‖B‖ < 1 := lt_of_le_of_lt hb (by exact_mod_cast hK.1)
  intro x y he
  let v := x-y
  have hv : D v = 0 := by simp [v,he]
  have hfix : fixed v = 0 := by rw [← hf,ContinuousLinearMap.comp_apply,hv,map_zero]
  have hlast : B (last v) = last v := by
    change last (ins (last v)) - last (D (ins (last v))) = last v
    rw [ins_last hfix,hv,map_zero,sub_zero]
  have hz : last v = 0 := by
    by_contra hn
    have hnorm := B.le_opNorm (last v)
    rw [hlast] at hnorm
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hb').not_ge hnorm
  exact sub_eq_zero.mp (show v = 0 by rw [← ins_last hfix,hz,map_zero])

end ShearDeriv

/-- Contraction in l suffices to give a smooth local inverse off the
vertex of the cone. -/
theorem shear_regular (g : Param → Block → Y)
    (contract : ∀ p h t W l, ∃ K : ℝ≥0, ContractingWith K (fun u => g p (h,t,W,u) + l))
    (smooth : ∀ z : Total, z.2 ≠ 0 → ContDiffAt ℝ ∞ (shearTotal g) z)
    (z : Total) (hz : z.2 ≠ 0) : ∃ L : Total ≃L[ℝ] Total,
    HasFDerivAt (shearTotal g) (L : Total →L[ℝ] Total) z := by
  have hd := ((smooth z hz).differentiableAt (by simp)).hasFDerivAt
  let D := (fderiv ℝ (shearTotal g) z).toLinearMap
  have hi : Injective D := ShearDeriv.injective g contract hd
  have hs : Surjective D := LinearMap.injective_iff_surjective.mp hi
  exact ⟨(LinearEquiv.ofBijective D ⟨hi,hs⟩).toContinuousLinearEquiv,hd⟩

def makeShear (g : Param → Block → Y)
    (start : ∀ x z, g (x,0) z = 0)
    (degree : ∀ p (c : ℝ), 0 < c → ∀ z, g p (c • z) = c • g p z)
    (contract : ∀ p h t W l, ∃ K : ℝ≥0, ContractingWith K (fun u => g p (h,t,W,u) + l))
    (smooth : ∀ z : Total, z.2 ≠ 0 → ContDiffAt ℝ ∞ (shearTotal g) z) : Shear :=
  ⟨g,start,degree,contract,smooth,shear_regular g contract smooth⟩

#print axioms shear_regular
#print axioms makeShear
end Closing.Local

