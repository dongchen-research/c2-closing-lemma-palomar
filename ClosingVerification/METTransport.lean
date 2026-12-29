module

public import ClosingVerification.METTangent

@[expose] public section
/-! The derivative of the radial extension induces a continuous
linear cocycle on the tangent spaces of the product of spheres. -/

noncomputable section
namespace Closing.MET
open Global

def deriv (g : Global.Diff) (x : M) := fderiv ℝ (radial g) (embed x)

theorem deriv_cont (g : Global.Diff) : Continuous (deriv g) := by
  have he : Continuous embed := by unfold embed; fun_prop
  exact continuous_iff_continuousAt.mpr fun x =>
    ((g.forward x).continuousAt_fderiv (by decide)).comp he.continuousAt

theorem deriv_map (g : Global.Diff) (x : M) (v : A) (_hv : v ∈ tangent x) :
    deriv g x v ∈ tangent (g x) := by
  have hc : radial id ∘ radial g = radial g :=
    funext fun z => radial_embed id (g (Local.retract z))
  have hi := (radial_diff (g x)).hasFDerivAt
  rw [← radial_embed g x] at hi
  have h := (hi.comp (embed x) ((g.forward x).differentiableAt (by decide)).hasFDerivAt).fderiv
  rw [hc,radial_embed] at h
  rw [mem_tangent]
  exact (DFunLike.congr_fun h v).symm

theorem deriv_inverse (g : Global.Diff) (x : M) (v : A) (hv : v ∈ tangent x) :
    fderiv ℝ (radial g.homeo.symm) (embed (g x)) (deriv g x v) = v := by
  have hc : radial g.homeo.symm ∘ radial g = radial id := by
    funext z
    change radial g.homeo.symm (embed (g.homeo (Local.retract z))) = embed (Local.retract z)
    rw [radial_embed,g.homeo.symm_apply_apply]
  have hi := ((g.inverse (g x)).differentiableAt (by decide)).hasFDerivAt
  rw [← radial_embed g x] at hi
  have h := (hi.comp (embed x) ((g.forward x).differentiableAt (by decide)).hasFDerivAt).fderiv
  rw [hc,radial_embed] at h
  exact (DFunLike.congr_fun h v).symm.trans ((mem_tangent x v).mp hv)

theorem deriv_inj (g : Global.Diff) (x : M) : Set.InjOn (deriv g x) (tangent x) := by
  intro v hv w hw h
  exact (deriv_inverse g x v hv).symm.trans
    ((congrArg (fderiv ℝ (radial g.homeo.symm) (embed (g x))) h).trans (deriv_inverse g x w hw))

#print axioms deriv_cont
#print axioms deriv_map
#print axioms deriv_inj
end Closing.MET
