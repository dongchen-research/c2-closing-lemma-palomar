module

public import ClosingVerification.PlaneClock
public import ClosingVerification.SaddleModel

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Identification of the plane block in the actual saddle, in the same
units as the rotation test on the circle. -/
noncomputable section
namespace Closing.Local.Split
open Filter Topology Angular Saddle Saddle.GraphGrowth
set_option maxHeartbeats 1450000

def pairBlock (B : Concrete.Z →L[ℝ] Concrete.Z) : Saddle.Clock.V →L[ℝ] Saddle.Clock.V :=
  pairZ.toContinuousLinearMap.comp (B.comp pairZ.symm.toContinuousLinearMap)

theorem initial_matrix (r : Rates) :
    Saddle.Clock.matrix (pairBlock (weakQ r).toContinuousLinearMap) =
      ⟨-r.b*(3/5),r.b*(4/5),-r.b*(4/5),-r.b*(3/5)⟩ := by
  have ha (z : Saddle.Clock.V) : pairBlock (weakQ r).toContinuousLinearMap z =
      ((-r.b)*(-((-3*z.1+4*z.2)/5)),(-r.b)*(-((-4*z.1-3*z.2)/5))) := by
    change (((-r.b) • (-rotInv ![z.1,z.2])) 0,((-r.b) • (-rotInv ![z.1,z.2])) 1) = _
    simp [rotInv]
  simp only [Saddle.Clock.matrix,ha]
  congr 1 <;> ring

def unpair (E : Saddle.Clock.V ≃L[ℝ] Saddle.Clock.V) : Concrete.Z ≃L[ℝ] Concrete.Z :=
  (pairZ.trans E).trans pairZ.symm

variable {P : Type} [TopologicalSpace P] {p : P}

theorem conformal {B : P → Concrete.Z →L[ℝ] Concrete.Z} {r : Rates}
    (hc : ContinuousAt B p) (he : B p = (weakQ r).toContinuousLinearMap) :
    ∃ (E : P → Concrete.Z ≃L[ℝ] Concrete.Z) (γ θ : P → ℝ),
      Coordinates p (fun q => (E q).toEquiv) ∧ γ p = r.b ∧ θ p = phase ∧
      ContinuousAt γ p ∧ ContinuousAt θ p ∧ ∀ᶠ q in 𝓝 p, 0 < γ q ∧
      ∀ x, B q (E q x) = E q ((-γ q) • rotation (θ q) x) := by
  have h : ContinuousAt (fun q => pairBlock (B q)) p := by
    unfold pairBlock
    exact continuousAt_const.clm_comp (hc.clm_comp continuousAt_const)
  obtain ⟨E,γ,θ,hE,hγ,hθ,hγ',hθ',ha⟩ := Saddle.Clock.normalize (u := 3/5) (v := 4/5)
    r.hb (by norm_num) (by norm_num) h (by rw [he]; exact initial_matrix r)
  refine ⟨fun q => unpair (E q),γ,θ,hE.regroup pairZ,hγ,hθ,hγ',hθ',?_⟩
  filter_upwards [ha] with q hq
  refine ⟨hq.1,fun x => ?_⟩
  apply pairZ.injective
  change pairZ (B q (pairZ.symm (E q (pairZ x)))) =
    pairZ (pairZ.symm (E q (pairZ ((-γ q) • pairZ.symm (Saddle.Clock.spin (θ q) (pairZ x))))))
  rw [pairZ.apply_symm_apply,map_smul,pairZ.apply_symm_apply]
  exact hq.2 (pairZ x)

#print axioms initial_matrix
#print axioms conformal
end Closing.Local.Split
