module

public import ClosingVerification.NormalizedQ

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A conformal basis on Q preserves all five invariant planes. -/
noncomputable section
namespace Closing.Local.Split
open Filter Topology Angular Saddle Saddle.GraphGrowth
set_option maxHeartbeats 1650000

def liftZ (e : Concrete.Z ≃L[ℝ] Concrete.Z) : VQ ≃L[ℝ] VQ :=
  (e.prodCongr (ContinuousLinearEquiv.refl ℝ Y)).prodCongr
    (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ × Y))

theorem preserves (e : Concrete.Z ≃L[ℝ] Concrete.Z) :
    Invariant (liftZ e) := by
  intro x
  have h : (e x.1.1,x.1.2) = 0 ↔ x.1 = 0 := by
    constructor
    · intro he
      have hl : x.1.2 = 0 := congrArg Prod.snd he
      have hy : e x.1.1 = 0 := congrArg Prod.fst he
      exact Prod.ext ((map_eq_zero_iff e e.injective).mp hy) hl
    · intro he; simp [he]
  exact ⟨h,Iff.rfl,Iff.rfl,Iff.rfl,and_congr h Iff.rfl⟩

variable {P : Type} [TopologicalSpace P] {p : P}
theorem lift_regular {e : P → Concrete.Z ≃L[ℝ] Concrete.Z}
    (he : Coordinates p (fun q => (e q).toEquiv)) :
    Coordinates p (fun q => (liftZ (e q)).symm.toEquiv) := by
  have hy : RegularAt p (fun _ (x : VQ) => x.1.1) := RegularAt.const (by fun_prop)
  have hl : RegularAt p (fun _ (x : VQ) => x.1.2) := RegularAt.const (by fun_prop)
  have hu : RegularAt p (fun _ (x : VQ) => x.2) := RegularAt.const contDiff_snd
  refine ⟨?_,((he.bwd.comp hy).pair hl).pair hu,((he.fwd.comp hy).pair hl).pair hu⟩
  apply Equiv.ext
  intro x
  change (((e p).toEquiv.symm x.1.1,x.1.2),x.2) = x
  rw [he.base]
  rfl

theorem rotate_jet {f : VQ → VQ} (h : Invariant f) (hd : DifferentiableAt ℝ f 0)
    {B : Concrete.Z →L[ℝ] Concrete.Z} {D : Y →L[ℝ] Y}
    {A : ℝ →L[ℝ] ℝ} {J : (ℝ × Y) →L[ℝ] (ℝ × Y)}
    (hj : Decomposition (fderiv ℝ f 0) B 0 D A J)
    {e : Concrete.Z ≃L[ℝ] Concrete.Z} {γ θ : ℝ}
    (hy : ∀ x, B (e x) = e ((-γ) • rotation θ x)) :
    let g := (liftZ e).symm ∘ f ∘ liftZ e
    Invariant g ∧ ∀ y l t z, fderiv ℝ g 0 ((y,l),t,z) =
      (((-γ) • rotation θ y,D l),A t,J z) := by
  intro g
  let u := liftZ e
  refine ⟨(preserves e.symm).comp (h.comp (preserves e)),?_⟩
  intro y l t z
  have hd' : DifferentiableAt ℝ f (u 0) := by rw [map_zero]; exact hd
  have hv := (u.symm.toContinuousLinearMap.hasFDerivAt (x := f (u 0))).comp 0
    (hd'.hasFDerivAt.comp 0 u.toContinuousLinearMap.hasFDerivAt)
  rw [show fderiv ℝ g 0 = _ from hv.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,map_zero]
  change u.symm (fderiv ℝ f 0 ((e y,l),t,z)) = _
  rw [hj,hy,show (0 : Y →L[ℝ] Concrete.Z) l = 0 from rfl,add_zero]
  change ((e.symm (e ((-γ) • rotation θ y)),D l),A t,J z) = _
  rw [e.symm_apply_apply]

#print axioms lift_regular
#print axioms rotate_jet
end Closing.Local.Split
