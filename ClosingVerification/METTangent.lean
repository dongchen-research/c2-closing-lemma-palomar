module

public import ClosingVerification.LocalSphere
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section
/-! The tangent bundle of the product of spheres. The derivative of the
radial retraction fixes exactly the vectors perpendicular to the two radii. -/

noncomputable section
open Set Submodule Module
open scoped InnerProductSpace RealInnerProductSpace
namespace Closing.MET
open Global

theorem radial_diff (x : M) : DifferentiableAt ℝ (radial id) (embed x) :=
  (Local.retract_smooth x).differentiableAt (by decide)

theorem radial_deriv_continuousAt (x : M) :
    ContinuousAt (fderiv ℝ (radial id)) (embed x) :=
  (Local.retract_smooth x).continuousAt_fderiv (by decide)

def tangent (x : M) : Submodule ℝ A := (ℝ ∙ x.1.val)ᗮ.prod (ℝ ∙ x.2.val)ᗮ

private theorem diff_unit {n : ℕ} (x : ↥(Sphere n)) (v : E (n+1)) :
    v ∈ (ℝ ∙ x.val)ᗮ ↔
    fderiv ℝ (fun z => (Global.unit n z).val) x.val v = v := by
  let u : E (n+1) → E (n+1) := fun z => (Global.unit n z).val
  have hne := ne_zero_of_mem_unit_sphere x
  have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hd : DifferentiableAt ℝ u x.val := (Local.unit_smooth n x).differentiableAt (by decide)
  have hnorm : HasFDerivAt (fun z => ‖z‖) (innerSL ℝ x.val) x.val := by
    have h := (hasStrictFDerivAt_norm_sq x.val).hasFDerivAt.sqrt (by rw [hx,one_pow]; exact one_ne_zero)
    simp only [Real.sqrt_sq (norm_nonneg _),hx] at h
    convert h using 1
    ext w
    simp [two_smul]
    ring
  have hid : (fun z : E (n+1) => ‖z‖) • u = id := by
    funext z
    change ‖z‖ • (Global.unit n z).val = z
    by_cases hz : z = 0
    · simp [hz]
    simp only [Global.unit,dite_eq_right hz,smul_inv_smul₀ (norm_ne_zero_iff.mpr hz)]
  have hprod := hnorm.smul hd.hasFDerivAt
  rw [hid,hx,one_smul,show u x.val = x.val from congrArg Subtype.val (Global.unit_val n x)] at hprod
  have he := DFunLike.congr_fun (hprod.unique (hasFDerivAt_id x.val)) v
  change fderiv ℝ u x.val v + inner ℝ x.val v • x.val = v at he
  rw [mem_orthogonal_singleton_iff_inner_right]
  change _ ↔ fderiv ℝ u x.val v = v
  constructor
  · intro h
    simpa only [h,zero_smul,add_zero] using he
  · intro h
    rw [h,add_eq_left,smul_eq_zero] at he
    exact he.resolve_right hne

theorem mem_tangent (x : M) (v : A) :
    v ∈ tangent x ↔ fderiv ℝ (radial id) (embed x) v = v := by
  have h₁ := ((Local.unit_smooth 3 x.1).differentiableAt (by decide)).hasFDerivAt
  have h₂ := ((Local.unit_smooth 25 x.2).differentiableAt (by decide)).hasFDerivAt
  have h := ((h₁.comp (embed x) hasFDerivAt_fst).prodMk
    (h₂.comp (embed x) hasFDerivAt_snd)).fderiv
  unfold tangent
  rw [Submodule.mem_prod,diff_unit x.1,diff_unit x.2]
  change fderiv ℝ (radial id) (embed x) = _ at h
  rw [h,Prod.ext_iff]
  rfl

private theorem dim_sphere {n : ℕ} (x : ↥(Sphere n)) :
    Module.finrank ℝ (ℝ ∙ x.val)ᗮ = n := by
  have : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨by simp [E]⟩
  exact finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere x)

theorem dim_tangent (x : M) : Module.finrank ℝ (tangent x) = 28 := by
  unfold tangent
  rw [(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,dim_sphere x.1,dim_sphere x.2]

theorem closed_tangent : IsClosed {p : M × A | p.2 ∈ tangent p.1} := by
  have hc : Continuous (fun p : M × A => fderiv ℝ (radial id) (embed p.1)) := by
    have he : Continuous (fun p : M × A => embed p.1) := by unfold embed; fun_prop
    exact continuous_iff_continuousAt.mpr fun p =>
      (radial_deriv_continuousAt p.1).comp (f := fun p : M × A => embed p.1) he.continuousAt
  simp only [mem_tangent]
  exact isClosed_eq (hc.clm_apply continuous_snd) continuous_snd

#print axioms mem_tangent
#print axioms dim_tangent
#print axioms closed_tangent
end Closing.MET
