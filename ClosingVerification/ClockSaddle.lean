module

public import ClosingVerification.LinearClock

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The invariant-plane chart and the rotation chart may be fixed
simultaneously. The maps on the two weak blocks are measured at the fixed point. -/
noncomputable section
namespace Closing.Local.Split
open Filter Topology Angular Saddle Saddle.GraphGrowth
set_option maxHeartbeats 2100000
variable {P : Type} [TopologicalSpace P] {p : P}

structure ClockForm {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (p : P) (r : Rates)
    (f : P → Space X Y ℝ W → Space X Y ℝ W) (e : P → Space X Y ℝ W ≃ Space X Y ℝ W)
    (O : P → X ≃ₗᵢ[ℝ] X) (β A : P → ℝ) (D : P → Y →L[ℝ] Y) (J : P → W →L[ℝ] W) : Prop where
  coord : Coordinates p e
  regular : RegularAt p (fun q x => e q (f q ((e q).symm x)))
  base : β p = r.b ∧ A p = r.a
  varies : ContinuousAt β p ∧ ContinuousAt A p ∧ ContinuousAt D p ∧ ContinuousAt J p
  nearby : ∀ᶠ q in 𝓝 p, let g := fun x => e q (f q ((e q).symm x));
                         Invariant g ∧ g 0 = 0 ∧ ∀ y l t z,
                          fderiv ℝ g 0 ((y,l),t,z) =
                            (((-β q) • O q y, D q l),(-A q) * t,J q z)

theorem one_dim (A : ℝ →L[ℝ] ℝ) (x : ℝ) : A x = A 1 * x := by
  calc A x = A (x • (1:ℝ)) := by rw [smul_eq_mul,mul_one]
       _ = _ := by rw [map_smul,smul_eq_mul,mul_comm]

theorem clockP {r : Rates} {f : P → VP → VP} {e : P → VP ≃ VP}
    (hr : RegularAt p f) (hn : f p = diagP r) (h : Prepared p f e) :
    ∃ β A D J, ClockForm p r f e (fun _ => LinearIsometryEquiv.refl ℝ ℝ) β A D J := by
  obtain ⟨B,D,A,J,he,hB,hD,hA,hJ,hg⟩ := h
  have hz := hg.self_of_nhds.2.2
  rw [he.base,hn] at hz
  change Decomposition (fderiv ℝ (diagP r) 0) _ _ _ _ _ at hz
  rw [show fderiv ℝ (diagP r) 0 = _ from (diagP r).toContinuousLinearMap.fderiv] at hz
  have hy : -r.b * (1:ℝ) = B p 1 + 0 :=
    congrArg (fun x : VP => x.1.1) (hz 1 0 0 0)
  have ht : -r.a * (1:ℝ) = A p 1 :=
    congrArg (fun x : VP => x.2.1) (hz 0 0 1 0)
  refine ⟨fun q => -B q 1,fun q => -A q 1,D,J,he,he.conjugate hr,⟨by linarith,by linarith⟩,
    ⟨(hB.clm_apply continuousAt_const).neg,(hA.clm_apply continuousAt_const).neg,hD,hJ⟩,?_⟩
  filter_upwards [hg] with q hq
  refine ⟨hq.1,hq.2.1,?_⟩
  intro y l t z
  rw [hq.2.2 y l t z,show (0 : Y →L[ℝ] ℝ) l = 0 from rfl,add_zero,neg_neg,neg_neg,
    one_dim (B q) y,one_dim (A q) t]
  rfl

theorem clockQ {r : Rates} {f : P → VQ → VQ} {e : P → VQ ≃ VQ}
    (hr : RegularAt p f) (hn : f p = diagQ r) (h : Prepared p f e) :
    ∃ (m : P → VQ ≃ VQ) (θ γ A : P → ℝ), ∃ D J, θ p = phase ∧ ContinuousAt θ p ∧
      ClockForm p r f m (fun q => rotation (θ q)) γ A D J := by
  obtain ⟨B,D,A,J,he,hB,hD,hA,hJ,hg⟩ := h
  have hz := hg.self_of_nhds.2.2
  rw [he.base,hn] at hz
  change Decomposition (fderiv ℝ (diagQ r) 0) _ _ _ _ _ at hz
  rw [show fderiv ℝ (diagQ r) 0 = _ from (diagQ r).toContinuousLinearMap.fderiv] at hz
  have hy : B p = (weakQ r).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    have hv : weakQ r x = B p x + 0 := congrArg (fun t : VQ => t.1.1) (hz x 0 0 0)
    rw [add_zero] at hv
    exact hv.symm
  have ht : -r.a * (1:ℝ) = A p 1 :=
    congrArg (fun x : VQ => x.2.1) (hz 0 0 1 0)
  obtain ⟨E,γ,θ,hrE,hγ,hθ,hγ',hθ',hu⟩ := conformal hB hy
  have hem := he.trans (lift_regular hrE)
  refine ⟨_,θ,γ,fun q => -A q 1,D,J,hθ,hθ',hem,hem.conjugate hr,⟨hγ,by linarith⟩,
    ⟨hγ',(hA.clm_apply continuousAt_const).neg,hD,hJ⟩,?_⟩
  have ht' : ContinuousAt (fun q => (q,(0:VQ))) p :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [hg,hu,ht'.eventually (he.conjugate hr 0).smooth] with q hq hv hs
  let g := fun x => e q (f q ((e q).symm x))
  have hd : DifferentiableAt ℝ g 0 := Center.first_diff hs
  have hrot := rotate_jet hq.1 hd hq.2.2 hv.2
  refine ⟨hrot.1,hrot.1.zero,?_⟩
  intro y l t z
  rw [neg_neg,← one_dim]
  exact hrot.2 y l t z

#print axioms clockP
#print axioms clockQ
end Closing.Local.Split
