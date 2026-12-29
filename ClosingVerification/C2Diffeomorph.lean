module

public import ClosingVerification.C2Manifold
public import Mathlib.Geometry.Manifold.Diffeomorph

@[expose] public section
/-! Identification of the project's diffeomorphisms with the intrinsic
C² diffeomorphisms for the product manifold in Mathlib. -/
noncomputable section
namespace Closing.Charts
open Global

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

abbrev Intrinsic := Diffeomorph model model M M 2

/-- Both ways of bundling a C² diffeomorphism keep its underlying map
and inverse unchanged. -/
def bundle : Diff ≃ Intrinsic where
  toFun g := ⟨g.homeo.toEquiv,
    (regular_iff_contMDiff (n := 2) (by decide) g).mp g.forward,
    (regular_iff_contMDiff (n := 2) (by decide) g.homeo.symm).mp g.inverse⟩
  invFun g := ⟨g.toHomeomorph,
    (regular_iff_contMDiff (n := 2) (by decide) g).mpr g.contMDiff,
    (regular_iff_contMDiff (n := 2) (by decide) g.symm).mpr g.symm.contMDiff⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem bundle_apply (g : Diff) (x : M) : bundle g x = g x := rfl

@[simp] theorem bundle_symm_apply (g : Intrinsic) (x : M) : bundle.symm g x = g x := rfl

@[simp] theorem bundle_inv_apply (g : Diff) (x : M) :
    (bundle g).symm x = g.homeo.symm x := rfl

@[simp] theorem bundle_symm_inv_apply (g : Intrinsic) (x : M) :
    (bundle.symm g).homeo.symm x = g.symm x := rfl

#print axioms bundle
end Closing.Charts
