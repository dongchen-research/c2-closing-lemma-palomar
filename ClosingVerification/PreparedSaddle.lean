module

public import ClosingVerification.SingleChart
public import ClosingVerification.FamilyDiagonal
public import ClosingVerification.RegroupErrors

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! The same near-identity chart works for all lengths. -/
noncomputable section
namespace Closing.Saddle.GraphGrowth
open Filter Topology
set_option maxHeartbeats 1750000
variable {P : Type} [TopologicalSpace P] {p : P}

variable {Y L T Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Y] [CompleteSpace L]
    [CompleteSpace T] [CompleteSpace Z]



theorem prepared
    (B : Y ≃L[ℝ] Y) (D : L ≃L[ℝ] L) (A : T ≃L[ℝ] T) (J : Z ≃L[ℝ] Z)
    {β u lam σ : ℝ}
    (hβ : 0 < β) (hβ' : β < 1) (hu : 0 < u) (hu' : u < 1)
    (hLam : lam < β^2) (hσ : σ < u^2)
    (hB : ‖B.toContinuousLinearMap‖ ≤ β) (hBi : ‖B.symm.toContinuousLinearMap‖ ≤ β⁻¹)
    (hA : ‖A.toContinuousLinearMap‖ ≤ u⁻¹) (hAi : ‖A.symm.toContinuousLinearMap‖ ≤ u)
    (hD : ‖D.toContinuousLinearMap‖ ≤ lam) (hJ : ‖J.symm.toContinuousLinearMap‖ ≤ σ)
    (R : P → Space Y L T Z → Space Y L T Z)
    (h : Vanishes p R) :
    let N := (B.prodCongr D).prodCongr (A.prodCongr J)
    ∃ (e : P → Space Y L T Z ≃ Space Y L T Z)
      (B' : P → Y →L[ℝ] Y) (D' : P → L →L[ℝ] L) (A' : P → T →L[ℝ] T)
      (J' : P → Z →L[ℝ] Z),
      Coordinates p e ∧ ContinuousAt B' p ∧ ContinuousAt D' p ∧
      ContinuousAt A' p ∧ ContinuousAt J' p ∧
      (∀ᶠ q in 𝓝 p, let g := fun x => e q (N ((e q).symm x) + R q ((e q).symm x));
                    Invariant g ∧ g 0 = 0 ∧
                    Decomposition (fderiv ℝ g 0) (B' q) 0 (D' q) (A' q) (J' q)) := by
  intro N
  obtain ⟨hr,h₀,ε,he,he₀,hs⟩ := h
  obtain ⟨c,e,hc,hc',hn,hv,hvi,huv,hw⟩ :=
    single_chart B D A J hβ hβ' hu hu' hLam hσ hB hBi hA hAi hD hJ R hr h₀ he he₀ hs
  let a := fun q => (Coordinates.shift (c q)).trans (e q)
  have ha : Coordinates p a :=
    (Coordinates.recenter hc' hc).trans (show Coordinates p e from ⟨hn,hv,hvi⟩)
  let f := fun q x => a q (N ((a q).symm x) + R q ((a q).symm x))
  have hf : RegularAt p f := ha.conjugate ((RegularAt.const N.contDiff).add hr)
  have hi : ∀ᶠ q in 𝓝 p, Invariant (f q) ∧ f q 0 = 0 := by
    filter_upwards [hw] with q hq
    refine ⟨hq.2,?_⟩
    have hz' : (e q).symm 0 = 0 := (e q).symm_apply_eq.mpr (huv q).2.2.symm
    have hk : N (c q) + R q (c q) = c q := hq.1
    change e q (N ((e q).symm 0 + c q) + R q ((e q).symm 0 + c q) - c q) = 0
    rw [hz',zero_add,hk,sub_self,(huv q).2.2]
  have hnom : f p = N.toContinuousLinearMap := by
    funext x
    simp [f,ha.base,h₀]
  have hd : Decomposition (fderiv ℝ (f p) 0) B.toContinuousLinearMap 0 D.toContinuousLinearMap
      A.toContinuousLinearMap J.toContinuousLinearMap := by
    rw [hnom,N.toContinuousLinearMap.fderiv]
    intro y l t z
    change ((B y,D l),A t,J z) = ((B y+0,D l),A t,J z)
    rw [add_zero]
  have hgap : ‖B.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖ < 1 := by
    apply (mul_le_mul hBi hD (norm_nonneg _) (by positivity)).trans_lt
    rw [inv_mul_lt_iff₀ hβ,mul_one]
    nlinarith
  obtain ⟨t,b,d,j,k,hc₁,h₁,hb,hd',hj,hk,hg⟩ :=
    diagonal_family hf (hi.mono fun _ hq => hq.1) hd hgap
  refine ⟨fun q => (a q).trans (t q),b,d,j,k,ha.trans hc₁,hb,hd',hj,hk,?_⟩
  filter_upwards [hg,hi] with q hq hi'
  refine ⟨hq.1,?_,hq.2⟩
  change t q (f q ((t q).symm 0)) = 0
  rw [(t q).symm_apply_eq.mpr (h₁ q).symm,hi'.2,h₁]

#print axioms prepared
end Closing.Saddle.GraphGrowth
