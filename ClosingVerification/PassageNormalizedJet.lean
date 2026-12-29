module

public import ClosingVerification.NormJet
public import ClosingVerification.ScaledBoundary
public import ClosingVerification.SignedClock
public import ClosingVerification.BoxBounds

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Quantitative hypotheses for the four normalized terminal components.
Only scalar inequalities enter the common choice of rates. -/
noncomputable section
namespace Closing.Local.Split.BoxForm
open Filter Topology Angular Saddle Saddle.GraphGrowth Passage Finset Saddle.Centered StripDomain
open scoped NNReal
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {X W E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Space X Y ℝ W → Space X Y ℝ W} {O : X ≃ₗᵢ[ℝ] X}
    {β A Λ σ C R γ δ M C₁ H K ω : ℝ} {ε : ℝ≥0}
    {B : BoxForm G O β A Λ σ C ε}
    {n : ℕ} {F : Space X Y ℝ W → Saddle.Path n (X × Y) (ℝ × W)}
    {s : E → X × Y} {u : E → ℝ × W} {x : E}


structure Budget (β A Λ σ γ δ R M C₁ H K ω : ℝ) (ε : ℝ≥0) : Prop where
  hR : 0 ≤ R
  hM : 0 ≤ M
  hγ : 0 ≤ γ
  hδ : 0 < δ
  order : γ ≤ β
  small : 1 ≤ M
  ds : γ^2 ≤ δ
  du : β^2/A ≤ δ
  gs : γ^2 ≤ β/A
  ha : A⁻¹*ε*R ≤ 1/2
  he : 2*ε*R ≤ Λ
  ht : σ*(2*ε*R) ≤ 1/2
  slope : A*(2*σ) < β
  low : 2*Λ ≤ β^2
  high : 2*σ ≤ δ
  hk : 1 ≤ K
  hk' : (2*M)^2*stableFactor ε β R*R ≤ K
  hj : 2*ε*K*(2*M*R) ≤ 1/2
  hc : 1 ≤ C₁
  hc' : unstableFactor ε A⁻¹ R ≤ C₁
  hc'' : 1/(1-(1/2+2*ε)) ≤ C₁
  hh : (2*M)/(1-(1/2+2*ε)) ≤ H
  hh' : mixedFactor ε A⁻¹ β R*M + unstableFactor ε A⁻¹ R*(2*M) ≤ H
  weakS : 2*M*((ε*stableFactor ε β R)/β*R) ≤ ω
  weakU : Real.exp (2*(2*ε*K)*(2*M*R))*(2*(2*ε*K)*((2*M*R)*M +
    ((A*(2*σ)/β)/(1-A*(2*σ)/β)))) ≤ ω
  fastS : (2*Λ/β^2)*(2*M*R) ≤ ω
  fastU : (2*σ/δ)*(2*M*R) ≤ ω
  hessS : (2*ε*(2/(1-(1/2+2*ε)))^2/(1-(1/2+2*ε)))*(2*M)^2 ≤ ω
  hessU : Real.exp (2*ε*R/A⁻¹)*(C₁*(2*ε)*(C₁*(2*ε)+2/(1-A⁻¹))*
    ((stableFactor ε β R*M)^2 + H^2)) ≤ ω


structure AffineEnds (s : E → X × Y) (u : E → ℝ × W) (x : E)
    (n : ℕ) (β γ R M : ℝ) (ε : ℝ≥0) : Prop where
  cs : ContDiff ℝ 2 s
  cu : ContDiff ℝ 2 u
  size : ‖s x‖ + ‖u x‖ + 2*M ≤ (1-(1/2+2*ε))*R
  js : j1 s x ≤ M*γ^n
  ju : j1 u x ≤ M*β^n
  weak : |(u x).1| ≤ M*β^n
  hs : j2 s x = 0
  hu : j2 u x = 0

structure Terminals (O : X ≃ₗᵢ[ℝ] X)
    (F : Space X Y ℝ W → Saddle.Path n (X × Y) (ℝ × W))
    (s : E → X × Y) (u : E → ℝ × W) (x : E) (β A δ ω : ℝ) : Prop where
  clock : NormJet (fun y => ((-β)^n)⁻¹ • (sAt F n (pair s u y)).1 - O^[n] (s y).1) x ω
  scalar : NormJet (fun y => ((β/A)^n)⁻¹ • (uAt F 0 (pair s u y)).1 -
    ((-β)^n)⁻¹ • (u y).1) x ω
  left : NormJet (fun y => (β^(2*n))⁻¹ • (sAt F n (pair s u y)).2) x ω
  right : NormJet (fun y => (δ^n)⁻¹ • (uAt F 0 (pair s u y)).2) x ω

end Closing.Local.Split.BoxForm
