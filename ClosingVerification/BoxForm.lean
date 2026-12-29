module

public import ClosingVerification.ClockControl
public import ClosingVerification.PassageUniform
public import ClosingVerification.PassageFirstJet

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Boundary solutions for the actual saddle step. Both the smooth
dependence on the entire boundary and agreement with every finite orbit
are for one and the same family of solutions. -/
noncomputable section
namespace Closing.Local.Split
open Filter Topology Angular Saddle Saddle.GraphGrowth Passage Finset
open scoped NNReal
set_option maxHeartbeats 1500000

variable {P X W : Type} [TopologicalSpace P] {p : P}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Space X Y ℝ W → Space X Y ℝ W} {O : X ≃ₗᵢ[ℝ] X}
    {β A Λ σ C R : ℝ} {ε : ℝ≥0}

structure BoxForm (G : Space X Y ℝ W → Space X Y ℝ W) (O : X ≃ₗᵢ[ℝ] X)
    (β A Λ σ C : ℝ) (ε : ℝ≥0) where
  H : Y →L[ℝ] Y
  M : W ≃L[ℝ] W
  u : Space X Y ℝ W → Space X Y ℝ W
  hc : Centered u ε
  hp : FlatPlanes u
  ha : 0 < A
  hb : 0 < β
  dh : ‖H‖ < Λ
  dm : ‖M.symm.toContinuousLinearMap‖ < σ
  scale : Λ < β
  speed : σ < A⁻¹
  stable : β ≤ 1/2
  unstable : A⁻¹ ≤ 1/2
  gap : (1:ℝ)/2 + 2*ε < 1
  step : ∀ x, ‖x‖ ≤ C → G x = (((-β) • O x.1.1,H x.1.2),(-A)*x.2.1,M x.2.2) + u x

namespace BoxForm
variable (B : BoxForm G O β A Λ σ C ε)
def Solves {n : ℕ} (F : Space X Y ℝ W → Saddle.Path n (X × Y) (ℝ × W)) : Prop :=
  solved (contracting O B.H β) (expanding B.M B.ha)
    (fun x => (B.u x).1) (fun x => (B.u x).2) F

theorem blocks : Blocks (contracting O B.H β) (expanding B.M B.ha).symm.toContinuousLinearMap
    (fun x => (B.u x).1) (fun x => (B.u x).2) A⁻¹ β (1/2) ε :=
  of_flat O B.H B.M B.hc B.hp B.ha B.hb (B.dh.trans B.scale).le
    (B.dm.trans B.speed).le B.unstable B.stable B.gap

include B in
theorem boundary [FiniteDimensional ℝ X] [FiniteDimensional ℝ W] (n : ℕ) :
    ∃ F : Space X Y ℝ W → Saddle.Path n (X × Y) (ℝ × W), ContDiff ℝ 2 F ∧ B.Solves F ∧
      ∀ (z : Space X Y ℝ W) (R : ℝ), ‖z.1‖ + ‖z.2‖ + 2 ≤ (1-(1/2+2*ε))*R →
      A⁻¹*ε*R ≤ 1/2 →
      (mass n (pathSize (sAt F) (uAt F) z) ≤ R) ∧
      (mass n (fun i => j2 (sAt F i) z + j2 (uAt F i) z) ≤
        2*ε*(2/(1-(1/2+2*ε)))^2/(1-(1/2+2*ε))) ∧
      ∀ i ≤ n, (‖sAt F i z‖ + j1 (sAt F i) z ≤ stableFactor ε β R * β^i ∧
        ‖uAt F i z‖ + j1 (uAt F i) z ≤ unstableFactor ε A⁻¹ R * (A⁻¹)^(n-i)) :=
  uniform_passage n B.blocks

variable {B} {n : ℕ} {F : Space X Y ℝ W → Saddle.Path n (X × Y) (ℝ × W)}
theorem Solves.actual (h : B.Solves F) (x : ℕ → Space X Y ℝ W)
    (hx : ∀ i ≤ n, ‖x i‖ ≤ C) (hstep : ∀ i < n, x (i+1) = G (x i)) :
    F ((x 0).1,(x n).2) = fun j => x j.val := by
  apply (h _ _).mpr
  refine ⟨rfl,rfl,?_⟩
  intro i
  change x (i.val+1) = _
  rw [hstep i.val i.isLt,B.step _ (hx i.val i.isLt.le)]
  rfl

end BoxForm
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ W]
    {r : Rates} {f : P → Space X Y ℝ W → Space X Y ℝ W}
    {e : P → Space X Y ℝ W ≃ Space X Y ℝ W}
    {O : P → X ≃ₗᵢ[ℝ] X} {β A : P → ℝ}
    {H : P → Y →L[ℝ] Y} {J : P → W →L[ℝ] W}

theorem ClockForm.boxForm (h : ClockForm p r f e O β A H J)
    {B₀ : X ≃L[ℝ] X} {L₀ : Y ≃L[ℝ] Y} {T₀ : ℝ ≃L[ℝ] ℝ} {M₀ : W ≃L[ℝ] W}
    (hn : f p = (B₀.prodCongr L₀).prodCongr (T₀.prodCongr M₀))
    {C Λ σ : ℝ} {ε : ℝ≥0} (hb : r.b < 1/2) (ha : r.a⁻¹ < 1/2)
    (hl : ‖L₀.toContinuousLinearMap‖ < Λ) (hm : ‖M₀.symm.toContinuousLinearMap‖ < σ)
    (hΛ : Λ < r.b) (hσ : σ < r.a⁻¹) (hC : 0 < C) (he : 0 < ε)
    (hgap : (1:ℝ)/2+2*ε < 1) :
    ∀ᶠ q in 𝓝 p, Nonempty (BoxForm (fun x => e q (f q ((e q).symm x))) (O q)
      (β q) (A q) Λ σ C ε) := by
  let L := (B₀.prodCongr L₀).prodCongr (T₀.prodCongr M₀)
  let g (q : P) (x : Space X Y ℝ W) := e q (f q ((e q).symm x))
  have hg : g p = L.toContinuousLinearMap := by unfold g; rw [h.coord.base,hn]; rfl
  have hx := h.nearby.self_of_nhds.2.2
  change ∀ y l t z, fderiv ℝ (g p) 0 ((y,l),t,z) = _ at hx
  rw [hg,L.toContinuousLinearMap.fderiv] at hx
  have hj : J p = M₀.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun z => (congrArg (fun w => w.2.2) (hx 0 0 0 z)).symm
  have hd : H p = L₀.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun l => (congrArg (fun w => w.1.2) (hx 0 l 0 0)).symm
  obtain ⟨hβ,hA,hH,hJ⟩ := h.varies
  have hv : ∀ᶠ q in 𝓝 p, Invariant (g q) := h.nearby.mono fun _ hh => hh.1
  have hu := passage_normal h.regular hg hv he hC
  have hA' := hA.inv₀ (by rw [h.base.2]; exact r.ha.ne')
  rw [← h.base.1] at hb hΛ
  rw [← h.base.2] at ha hσ
  filter_upwards [hu,h.nearby,close_fast hJ hj hm,hH.norm.eventually
    (gt_mem_nhds (by rwa [hd] : ‖H p‖ < Λ)),hA.eventually (lt_mem_nhds
    (show 0 < A p by rw [h.base.2]; exact r.ha)),hβ.eventually (lt_mem_nhds
    (show 0 < β p by rw [h.base.1]; exact r.hb)),hA'.eventually (gt_mem_nhds ha),
    hβ.eventually (gt_mem_nhds hb),hβ.eventually (lt_mem_nhds hΛ),
    hA'.eventually (lt_mem_nhds hσ)] with q hq hj' hm' hd' ha' hb' hu' hv' hl' ht'
  obtain ⟨u,hu₁,hu₂,hu₃⟩ := hq
  obtain ⟨M,hM,hM'⟩ := hm'
  refine ⟨⟨H q,M,u,hu₁,hu₂,ha',hb',hd',hM',hl',ht',hv'.le,hu'.le,hgap,?_⟩⟩
  intro x hx
  refine (hu₃ x hx).trans ?_
  have heq := hj'.2.2 x.1.1 x.1.2 x.2.1 x.2.2
  rw [hM] at heq
  exact congrArg (fun z => z + u x) heq

#print axioms BoxForm.boundary
#print axioms BoxForm.Solves.actual
#print axioms ClockForm.boxForm
end Closing.Local.Split
