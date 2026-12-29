module

public import ClosingVerification.JetTotal
public import ClosingVerification.DataMaps

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

noncomputable section
open Filter Set Topology Function Metric
namespace Closing.StripDomain
open Angular Local Local.Escape Mixed Center Global StripPeriodic Local.Split
open Fold Fold.Nominal PerturbImplicit StripObserved
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    {e : Extension a p C} {g : Global.Diff}
    {k : ℕ} {θ ρ : ℝ} {j : StripStep.Entry} {m : Functions e g}

namespace NormJet
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {u : E → F} {ε η : ℝ}

theorem apply_bound (hu : NormJet u x ε) (A : F →L[ℝ] G) (ha : ∀ z, ‖A z‖ ≤ ‖z‖) :
    NormJet (fun y => A (u y)) x ε := by
  have hb : ‖A‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by
    rw [one_mul];exact ha z)
  exact (hu.post A).mono (mul_le_of_le_one_left hu.nonneg hb)

theorem fst {v : E → F × G} (hu : NormJet v x ε) : NormJet (fun y => (v y).1) x ε :=
  hu.apply_bound (ContinuousLinearMap.fst ℝ F G) (fun _ => le_max_left _ _)

theorem opposite (hu : NormJet u x ε) : NormJet (fun y => -u y) x ε := by
  simpa using hu.scale (-1)

theorem rotate {v : E → Concrete.Z} (hu : NormJet v x ε)
    (O : Concrete.Z ≃ₗᵢ[ℝ] Concrete.Z) (k : ℕ) :
    NormJet (fun y => O^[k] (v y)) x ε := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    simp only [iterate_succ_apply']
    exact ih.apply_bound O.toContinuousLinearEquiv.toContinuousLinearMap
      (fun z => (O.norm_map z).le)

def clockRead : Concrete.Z →L[ℝ] Clock :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

theorem fromZ {v : E → Concrete.Z} (hu : NormJet v x ε) :
    NormJet (fun y => (v y).ofLp) x ε :=
  hu.apply_bound clockRead (fun z => EuclideanClock.sup_le z.ofLp)

theorem change_eq {v : E → F} (hu : NormJet u x ε) (he : ∀ y, u y = v y) :
    NormJet v x ε := (funext he : u = v) ▸ hu

theorem adjust_plane {u v : E → Concrete.Z} {c : Concrete.Z} {r h l : ℝ}
    (O : Concrete.Z ≃ₗᵢ[ℝ] Concrete.Z) (k : ℕ)
    (he : NormJet (fun y => l⁻¹ • u y - O^[k] (v y)) x ε)
    (hv : NormJet (fun y => v y-c) x ε) (hr : |r| ≤ 2) (ht : h⁻¹ = r*l⁻¹) :
    NormJet (fun y => r • (O^[k] c).ofLp - h⁻¹ • (u y).ofLp) x (4*ε) := by
  have hi (z : Concrete.Z) : O^[k] (z-c) = O^[k] z - O^[k] c := by
    clear he
    induction k with
    | zero => rfl
    | succ k ih => simp only [iterate_succ_apply',ih,map_sub]
  have h := ((he.add (hv.rotate O k)).fromZ.opposite.scale r)
  have h₁ := hv.nonneg
  refine (h.mono (by nlinarith)).change_eq ?_
  intro y
  change r • (-((l⁻¹ • u y - O^[k] (v y) + O^[k] (v y - c)).ofLp)) = _
  rw [hi,sub_add_sub_cancel,ht,mul_smul r]
  change r • (-(l⁻¹ • (u y).ofLp - (O^[k] c).ofLp)) = _
  rw [neg_sub,smul_sub]

theorem adjust_scalar {u v : E → ℝ} {r h l q : ℝ}
    (he : NormJet (fun y => q⁻¹ • u y - l⁻¹ • v y) x ε)
    (hr : |r| ≤ 2) (ht : h⁻¹ = r*l⁻¹) :
    NormJet (fun y => (r*(u y/q)) - v y/h) x (2*ε) := by
  refine ((he.scale r).mono (mul_le_mul_of_nonneg_right hr he.nonneg)).change_eq ?_
  intro y
  simp only [smul_eq_mul,div_eq_inv_mul,ht]
  ring

end NormJet
#print axioms NormJet.adjust_plane
end Closing.StripDomain
