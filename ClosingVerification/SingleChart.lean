module

public import ClosingVerification.FixedCenter
public import ClosingVerification.SpectralChart
public import ClosingVerification.InverseDeviates

@[expose] public section
/-! A single choice of coordinates for all visits to a saddle. -/
noncomputable section
namespace Closing.Saddle.GraphGrowth
open Filter Topology
open scoped NNReal
set_option maxHeartbeats 2000000

theorem offset {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E ≃L[ℝ] E) (ha : ‖A.toContinuousLinearMap‖ < 1) :
    ∃ B : E ≃L[ℝ] E, ∀ x, B x = x - A x := by
  obtain ⟨u,hu⟩ := IsUnit.one_sub_of_norm_lt_one ha
  refine ⟨ContinuousLinearEquiv.ofUnit u,fun x => ?_⟩
  change (u : E →L[ℝ] E) x = _
  rw [hu]; rfl

variable {P : Type} [TopologicalSpace P] {p : P}

variable {Y L T Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Y] [CompleteSpace L]
    [CompleteSpace T] [CompleteSpace Z]



theorem single_chart
    (B : Y ≃L[ℝ] Y) (D : L ≃L[ℝ] L) (A : T ≃L[ℝ] T) (J : Z ≃L[ℝ] Z)
    {β u lam σ : ℝ}
    (hβ : 0 < β) (hβ' : β < 1) (hu : 0 < u) (hu' : u < 1)
    (hLam : lam < β^2) (hσ : σ < u^2)
    (hB : ‖B.toContinuousLinearMap‖ ≤ β) (hBi : ‖B.symm.toContinuousLinearMap‖ ≤ β⁻¹)
    (hA : ‖A.toContinuousLinearMap‖ ≤ u⁻¹) (hAi : ‖A.symm.toContinuousLinearMap‖ ≤ u)
    (hD : ‖D.toContinuousLinearMap‖ ≤ lam) (hJ : ‖J.symm.toContinuousLinearMap‖ ≤ σ)
    (R : P → Space Y L T Z → Space Y L T Z)
    (hr : RegularAt p R) (h₀ : R p = 0) {ε : P → ℝ≥0}
    (he : Tendsto (fun q => (ε q : ℝ)) (𝓝 p) (𝓝 0)) (he₀ : ε p = 0)
    (hs : ∀ᶠ q in 𝓝 p, Errors (R q) (ε q)) :
    let N := (B.prodCongr D).prodCongr (A.prodCongr J)
    ∃ (c : P → Space Y L T Z) (e : P → Space Y L T Z ≃ Space Y L T Z),
      c p = 0 ∧ ContinuousAt c p ∧ e p = Equiv.refl _ ∧
      RegularAt p (fun q => ⇑(e q)) ∧ RegularAt p (fun q => ⇑(e q).symm) ∧
      (∀ q, ContDiff ℝ 2 (e q) ∧ ContDiff ℝ 2 (e q).symm ∧ e q 0 = 0) ∧
      ∀ᶠ q in 𝓝 p, N (c q) + R q (c q) = c q ∧
        Invariant (fun x =>
          let y := (e q).symm x + c q
          e q (N y + R q y - c q)) := by
  intro N
  obtain ⟨s,hs'⟩ := offset (B.prodCongr D)
    ((prod_bound hB (hD.trans (by nlinarith))).trans_lt hβ')
  let K := A.prodCongr J
  obtain ⟨t,ht⟩ := offset K.symm
    ((prod_bound hAi (hJ.trans (by nlinarith))).trans_lt hu')
  let H := s.prodCongr ((t.trans K).trans (ContinuousLinearEquiv.neg ℝ))
  have hi (x : Space Y L T Z) : H x = x - N x := by
    apply Prod.ext
    · exact hs' x.1
    · change -K (t x.2) = x.2 - K x.2
      rw [ht,map_sub,K.apply_symm_apply,neg_sub]
  obtain ⟨c,hc,hc',hk,hd⟩ := centered (T := N.toContinuousLinearMap) hr h₀ he he₀ hs H hi
  obtain ⟨f,hf,h₁,h₂⟩ := hd.invert N
  obtain ⟨w,e,hn,hv,hvi,huv,hw⟩ :=
    spectral_chart f B D A J hβ hβ' hu hu' hLam hσ hB hBi hA hAi hD hJ h₁ h₂
  refine ⟨c,e,hc,hc',hn,hv,hvi,huv,?_⟩
  filter_upwards [hk,hf,hw] with q hq hq' hw'
  refine ⟨hq,?_⟩
  have hv' := hw'.2
  change Invariant (fun x => e q (f q ((e q).symm x))) at hv'
  rw [hq'] at hv'
  exact hv'

#print axioms single_chart
end Closing.Saddle.GraphGrowth
