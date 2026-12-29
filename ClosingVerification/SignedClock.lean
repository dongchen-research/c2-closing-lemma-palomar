module

public import ClosingVerification.ClockJet

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
noncomputable section
namespace Closing.Local.Split.BoxForm
open Filter Topology Angular Saddle Saddle.GraphGrowth Passage Finset Saddle.Centered
open scoped NNReal
set_option maxHeartbeats 1350000
variable {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Space X Y ℝ W → Space X Y ℝ W} {O : X ≃ₗᵢ[ℝ] X}
    {β A Λ σ C R : ℝ} {ε : ℝ≥0}
    {B : BoxForm G O β A Λ σ C ε}
    {n : ℕ} {F : Space X Y ℝ W → Saddle.Path n (X × Y) (ℝ × W)}

theorem Solves.clock (h : B.Solves F) (hf : ContDiff ℝ 2 F) (z : Space X Y ℝ W)
    (hR : 0 ≤ R) (hr : mass n (pathSize (sAt F) (uAt F) z) ≤ R)
    (hs : ∀ i ≤ n, ‖sAt F i z‖ + j1 (sAt F i) z ≤ stableFactor ε β R * β^i) :
    let y := fun i w => (sAt F i w).1
    let δ := (↑ε * stableFactor ε β R)/β * R
    ‖(((-β)^n)⁻¹) • (O.symm^[n] (y n z)) - y 0 z‖ ≤ δ ∧
    ∀ v : Space X Y ℝ W,
      ‖(((-β)^n)⁻¹) • (O.symm^[n] (fderiv ℝ (y n) z v)) - fderiv ℝ (y 0) z v‖ ≤ δ*‖v‖ := by
  let y := fun i w => (sAt F i w).1
  let e := fun i => (ContinuousLinearMap.fst ℝ X Y) ∘
    ((fun x => (B.u x).1) ∘ Passage.pair (sAt F i) (uAt F i))
  have h₁ : solved (contracting O B.H β) (expanding B.M B.ha)
      (fun x => (B.u x).1) (fun x => (B.u x).2) F := h
  have hw := h₁.family hf
  have hm := B.blocks.planeS
  have hd (i : ℕ) (hi : i < n) := df (hm.smooth.comp ((hw.cs i hi.le).prodMk (hw.cu i hi.le))) z
  have hy (i : ℕ) (hi : i < n) : DifferentiableAt ℝ (y i) z := df (hw.cs i hi.le).fst z
  have he (i : ℕ) (hi : i < n) : DifferentiableAt ℝ (e i) z :=
    (ContinuousLinearMap.fst ℝ X Y).differentiableAt.comp z (hd i hi)
  have hstep (i : ℕ) (hi : i < n) :
      y (i+1) = fun w => (-β) • O (y i w) + e i w := by
    funext w
    unfold y
    rw [(hw.step i hi).1]
    rfl
  have hj (i : ℕ) (hi : i < n) : ‖jetAt (e i) z‖ ≤
      ↑ε * stableFactor ε β R * β^i * pathSize (sAt F) (uAt F) z i := by
    rw [mul_assoc (ε:ℝ) _ (β^i)]
    exact (jetAt_bound (ContinuousLinearMap.fst ℝ X Y) norm_fst_le (hd i hi)).trans
      (hm.jet_bound ε.coe_nonneg i (hw.cs _ hi.le) (hw.cu _ hi.le) (hs i hi.le))
  have hk : 0 ≤ ↑ε * stableFactor ε β R := by unfold stableFactor; positivity
  obtain ⟨hval,hdv⟩ := signed_jet O B.hb hk z hy he hstep hj
  have hsize : ∑ i ∈ range n, pathSize (sAt F) (uAt F) z i ≤ R := by
    refine (sub_mass ?_ (Nat.le_succ n)).trans hr
    intro j _
    unfold pathSize j1
    positivity
  have ht := mul_le_mul_of_nonneg_left hsize (div_nonneg hk B.hb.le)
  exact ⟨hval.trans ht,fun v => (hdv v).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))⟩

#print axioms Solves.clock
end Closing.Local.Split.BoxForm
