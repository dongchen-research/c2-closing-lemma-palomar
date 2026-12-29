module
public import Mathlib.Analysis.InnerProductSpace.Calculus

public import ClosingVerification.GlobalModel
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section
/-! Radial regularity on the product of spheres and stereographic
coordinates for the base of the compactly supported construction. -/
noncomputable section
open scoped ContDiff InnerProductSpace RealInnerProductSpace
open Metric Set Filter Topology Module
namespace Closing.Local
open Global

theorem unit_smooth (n : ℕ) (x : ↥(Sphere n)) :
    ContDiffAt ℝ ∞ (fun y => (Global.unit n y).val) x.val := by
  have hx := ne_zero_of_mem_unit_sphere x
  have h : ContDiffAt ℝ ∞ (fun y : E (n+1) => ‖y‖⁻¹ • y) x.val := by
    have hi : ContDiffAt ℝ ∞ (fun y : E (n+1) => y) x.val := contDiffAt_id
    exact ((hi.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul hi
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hx] with y hy
  simp only [Global.unit,dite_eq_right (show y ≠ 0 from hy)]

theorem unit_cont (n : ℕ) (x : ↥(Sphere n)) : ContinuousAt (Global.unit n) x.val := by
  exact tendsto_subtype_rng.mpr (unit_smooth n x).continuousAt

def retract (p : A) : M := (Global.unit 3 p.1,Global.unit 25 p.2)

@[simp] theorem retract_embed (x : M) : retract (embed x) = x := by
  simp [retract,embed,unit_val]

theorem retract_cont (x : M) : ContinuousAt retract (embed x) :=
  by
  have h₁ : ContinuousAt (fun p : A => Global.unit 3 p.1) (embed x) :=
    ContinuousAt.comp (f := Prod.fst) (g := Global.unit 3) (x := embed x)
      (unit_cont 3 x.1) continuousAt_fst
  have h₂ : ContinuousAt (fun p : A => Global.unit 25 p.2) (embed x) :=
    ContinuousAt.comp (f := Prod.snd) (g := Global.unit 25) (x := embed x)
      (unit_cont 25 x.2) continuousAt_snd
  exact h₁.prodMk_nhds h₂

theorem retract_smooth (x : M) : ContDiffAt ℝ ∞ (embed ∘ retract) (embed x) :=
  ((unit_smooth 3 x.1).comp (embed x) contDiffAt_fst).prodMk
    ((unit_smooth 25 x.2).comp (embed x) contDiffAt_snd)

theorem regular_cont {F : M → M} (h : Regular ∞ F) : Continuous F := by
  have he : Continuous embed := by unfold embed; fun_prop
  have hf : Continuous (embed ∘ F) := by
    have heq : embed ∘ F = radial F ∘ embed := by
      funext x
      exact (radial_embed F x).symm
    rw [heq]
    exact continuous_iff_continuousAt.mpr fun x => (h x).continuousAt.comp he.continuousAt
  have h₁ : Continuous (fun x => (F x).1) :=
    (continuous_induced_rng (f := Subtype.val) (g := fun x => (F x).1)).mpr hf.fst
  have h₂ : Continuous (fun x => (F x).2) :=
    (continuous_induced_rng (f := Subtype.val) (g := fun x => (F x).2)).mpr hf.snd
  exact h₁.prodMk h₂

def pole : ↥(Sphere 3) := ⟨EuclideanSpace.single 0 1, by simp [Sphere]⟩

local instance : Fact (finrank ℝ (E (3+1)) = 3 + 1) := ⟨by simp [E]⟩

abbrev Plane := ↥(ℝ ∙ pole.val)ᗮ

def frame : Plane ≃ₗᵢ[ℝ] E 3 :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3 (ne_zero_of_mem_unit_sphere pole)).repr

def proj (p : ↥(Sphere 3)) : E 3 := frame (stereoToFun pole.val p.val)
def fromPlane (p : E 3) : ↥(Sphere 3) :=
  stereoInvFun (norm_eq_of_mem_sphere pole) (frame.symm p)

theorem proj_fromPlane (p : E 3) : proj (fromPlane p) = p := by
  unfold proj fromPlane
  rw [stereo_right_inv (norm_eq_of_mem_sphere pole),frame.apply_symm_apply]

theorem fromPlane_proj (p : ↥(Sphere 3)) (h : p ≠ pole) : fromPlane (proj p) = p := by
  unfold fromPlane proj
  rw [frame.symm_apply_apply,stereo_left_inv (norm_eq_of_mem_sphere pole)
    (show p.val ≠ pole.val from fun he => h (Subtype.ext he))]

theorem fromPlane_ne (p : E 3) : fromPlane p ≠ pole :=
  stereoInvFun_ne_north_pole (norm_eq_of_mem_sphere pole) _

theorem fromPlane_smooth : ContDiff ℝ ∞ (fun x => (fromPlane x).val) :=
  contDiff_stereoInvFunAux.comp
    ((ℝ ∙ pole.val)ᗮ.subtypeL.contDiff.comp frame.symm.contDiff)

theorem fromPlane_cont : Continuous fromPlane :=
  continuous_induced_rng.mpr fromPlane_smooth.continuous

theorem proj_smooth (p : ↥(Sphere 3)) (h : p ≠ pole) :
    ContDiffAt ℝ ∞ (fun a => proj (Global.unit 3 a)) p.val := by
  have hi : innerSL ℝ pole.val p.val ≠ 1 :=
    fun he => h ((sphere_ext_iff pole p).mpr he).symm
  have ht : ContDiffAt ℝ ∞ (stereoToFun pole.val) p.val :=
    contDiffOn_stereoToFun.contDiffAt
      ((isOpen_ne_fun (innerSL ℝ pole.val).continuous continuous_const).mem_nhds hi)
  have hu := unit_smooth 3 p
  have h' : ContDiffAt ℝ ∞ (stereoToFun pole.val) (Global.unit 3 p.val).val := by
    rw [unit_val]; exact ht
  exact frame.contDiff.contDiffAt.comp _ (h'.comp (f := fun a => (Global.unit 3 a).val) p.val hu)

#print axioms proj_smooth
#print axioms regular_cont
end Closing.Local

