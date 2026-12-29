module

public import ClosingVerification.Switch
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Continuous coordinates for the 13 translations and their fixed
179-dimensional complement in the space of 12-by-16 linear errors. -/

noncomputable section
open Function
namespace Closing.Center
open Angular Switch

abbrev Jacobian := V →L[ℝ] Y
abbrev Hessian := V →L[ℝ] Jacobian

variable {Δ : ℝ} (d : Data Δ)

def axis : U →L[ℝ] V := LinearMap.toContinuousLinearMap uAxis

def jmap : Lin →L[ℝ] Jacobian := LinearMap.toContinuousLinearMap
  ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := Y)).toLinearMap.comp d.ι)

theorem sum_bijective : Bijective (d.system.translate.coprod d.ι) := by
  constructor
  · rintro ⟨x,y⟩ ⟨z,w⟩ h
    change d.system.translate x + d.ι y = d.system.translate z + d.ι w at h
    have he : d.ι (w-y) = d.system.translate (x-z) := by
      rw [map_sub,map_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (d.ι w),← h, add_comm])
    have hz : d.ι (w-y) = 0 := Submodule.disjoint_def.mp d.compl.disjoint _
      ⟨_,rfl⟩ ⟨_,he.symm⟩
    have hy := d.inj (hz.trans (map_zero _).symm)
    have hh := d.system.translate_injective (Sample.axis d.geom d.symm)
    have hx := hh (he.symm.trans (hz.trans (map_zero _).symm))
    exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy).symm
  · intro L
    have h : L ∈ LinearMap.range d.system.translate ⊔ LinearMap.range d.ι := by
      rw [sup_comm,Data.system,d.compl.sup_eq_top]
      trivial
    obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,hxy⟩ := Submodule.mem_sup.mp h
    exact ⟨(x,y),hxy⟩

def splitting : (U × Lin) ≃L[ℝ] Jacobian :=
  ((LinearEquiv.ofBijective _ (sum_bijective d)).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

def project : Jacobian →L[ℝ] U :=
  (ContinuousLinearMap.fst ℝ U Lin).comp (splitting d).symm.toContinuousLinearMap

def residual : Jacobian →L[ℝ] Lin :=
  (ContinuousLinearMap.snd ℝ U Lin).comp (splitting d).symm.toContinuousLinearMap

theorem split_apply (u : U) (j : Lin) :
    splitting d (u,j) = d.system.polarCLM (axis u) + jmap d j := by
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun y : Y => y + d.ι j x) (d.symm x (axis u))

theorem project_polar (u : U) : project d (d.system.polarCLM (axis u)) = u := by
  have he := split_apply d u 0
  rw [map_zero,add_zero] at he
  rw [← he]
  change ((splitting d).symm (splitting d (u,0))).1 = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem of_project_zero {L : Jacobian} (h : project d L = 0) :
    L = jmap d (residual d L) := by
  have he := split_apply d (project d L) (residual d L)
  rw [show splitting d (project d L, residual d L) = L from
    (splitting d).apply_symm_apply L,h,map_zero,map_zero,zero_add] at he
  exact he

#print axioms project_polar
#print axioms of_project_zero
end Closing.Center

