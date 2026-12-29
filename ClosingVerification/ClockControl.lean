module

public import ClosingVerification.ClockBudget
public import ClosingVerification.ClockErrors
public import ClosingVerification.ClockSaddle

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Uniform estimates in a fixed bounded region of the normalized
chart. Both restrictions on the visit length have been removed. -/
noncomputable section
namespace Closing.Local.Split
open Filter Topology Angular Saddle Saddle.GraphGrowth Passage Finset
open scoped NNReal
set_option maxHeartbeats 1750000

variable {P X W : Type} [TopologicalSpace P] {p : P}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

structure GoodPath (x : ℕ → Space X Y ℝ W) (n : ℕ) (O : X ≃ₗᵢ[ℝ] X)
    (β A D t : ℝ) : Prop where
  clock : ∃ η : ℝ, 0 ≤ η ∧ η/β * (∑ j ∈ range n, ‖x j‖) ≤ t/2 ∧
    ∀ j < n, ‖(x (j+1)).1.1 - (-β) • O (x j).1.1‖ ≤ η*β^j*‖x j‖
  weak : ∃ R η σ : ℝ, 0 ≤ η ∧ 0 ≤ σ ∧ A*σ < β ∧ 0 ≤ R ∧
    (∑ j ∈ range n, ‖x j‖) ≤ R ∧ η*R ≤ 1/2 ∧
    (∀ j < n, |(x (j+1)).2.1 - (-A)*(x j).2.1| ≤
        η*(‖x j‖*|(x j).2.1| + β^j*σ^(n-j))) ∧
    Real.exp (2*η*R) * (2*η*(R*D+2*((A*σ/β)/(1-A*σ/β)))) ≤ t

theorem good_path {x : ℕ → Space X Y ℝ W} {n : ℕ} {O : X ≃ₗᵢ[ℝ] X}
    {β A D t σ C : ℝ} {ε : ℝ≥0} {M : W ≃L[ℝ] W}
    {H : Y →L[ℝ] Y} {u : Space X Y ℝ W → Space X Y ℝ W}
    (h : Segment x n O H M β A ε u) (hb : Budget β A σ C D (8*C) ε t)
    (hm : ‖M.symm.toContinuousLinearMap‖ ≤ σ/2)
    (hx : ∀ i ≤ n, ‖x i‖ ≤ C) : GoodPath x n O β A D t := by
  have hs : 0 ≤ σ := by linarith [norm_nonneg M.symm.toContinuousLinearMap]
  have hc := (norm_nonneg _).trans (hx n le_rfl)
  have hr := (add_le_add ((norm_fst_le _).trans (hx 0 (Nat.zero_le _)))
    ((norm_snd_le _).trans (hx n le_rfl))).trans hb.data.le
  have hz := (norm_snd_le _).trans ((norm_snd_le _).trans (hx n le_rfl))
  have ht := (h.sharp hr hb.mass.le).1
  have hf : 0 ≤ stableFactor ε β (8*C) := by unfold stableFactor; positivity
  have hp := h.hb
  refine ⟨⟨_,mul_nonneg ε.coe_nonneg hf,?_,h.error hr hb.mass.le⟩,
    ⟨8*C,_,σ,?_,hs,hb.fast,by positivity,ht,hb.small.le,
      h.weak_error hm hb.strong.le hz hr hb.mass.le,hb.scalar.le⟩⟩
  · exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans hb.clock.le
  · positivity

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ W]
    {r : Rates} {f : P → Space X Y ℝ W → Space X Y ℝ W}
    {e : P → Space X Y ℝ W ≃ Space X Y ℝ W}
    {O : P → X ≃ₗᵢ[ℝ] X} {β A : P → ℝ}
    {H : P → Y →L[ℝ] Y} {J : P → W →L[ℝ] W}

theorem ClockForm.paths (h : ClockForm p r f e O β A H J)
    {B₀ : X ≃L[ℝ] X} {L₀ : Y ≃L[ℝ] Y} {T₀ : ℝ ≃L[ℝ] ℝ} {M₀ : W ≃L[ℝ] W}
    (hn : f p = (B₀.prodCongr L₀).prodCongr (T₀.prodCongr M₀))
    {C D t σ : ℝ} (hb : r.b < 1/2) (ha : r.a⁻¹ < 1/2)
    (hl : ‖L₀.toContinuousLinearMap‖ < r.b) (hm : ‖M₀.symm.toContinuousLinearMap‖ < σ/2)
    (hs : r.a * σ < r.b) (hC : 0 < C) (ht : 0 < t) :
    ∀ᶠ q in 𝓝 p, ∀ n : ℕ, ∀ x : ℕ → Space X Y ℝ W,
      (∀ i ≤ n, ‖x i‖ ≤ C) →
      (∀ i < n, x (i+1) = e q (f q ((e q).symm (x i)))) →
      GoodPath x n (O q) (β q) (A q) D t := by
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
  have hh : ∀ᶠ q in 𝓝 p, ‖H q‖ ≤ β q := by
    have hp : 0 < β p - ‖H p‖ := by rw [h.base.1,hd]; linarith
    filter_upwards [(hβ.sub hH.norm).eventually (lt_mem_nhds hp)] with q hq
    exact (sub_pos.mp hq).le
  obtain ⟨ε,he,hbq⟩ := budget (σ := σ) hβ hA (h.base.1.symm ▸ r.hb)
    (h.base.2.symm ▸ r.ha) (h.base.1.symm ▸ hb) (by rw [h.base.2]; exact ha)
    (by rw [h.base.1,h.base.2]; exact hs) hC D ht
  have hv : ∀ᶠ q in 𝓝 p, Invariant (g q) := h.nearby.mono fun _ hh => hh.1
  have hu := passage_normal h.regular hg hv he hC
  filter_upwards [hh,hbq,hu,h.nearby,close_fast hJ hj hm] with q hd' hq hq' hj' hm'
  obtain ⟨u,hu₁,hu₂,hu₃⟩ := hq'
  obtain ⟨M,hM,hM'⟩ := hm'
  have hs' : ‖M.symm.toContinuousLinearMap‖ ≤ (A q)⁻¹ := by
    have hh : σ < (A q)⁻¹ := by
      rw [← one_div,lt_div_iff₀ hq.ha,mul_comm]
      linarith [hq.fast,hq.stable]
    linarith [norm_nonneg M.symm.toContinuousLinearMap]
  intro n x hx' hstep
  have hseg : Segment x n (O q) (H q) M (β q) (A q) ε u := by
    refine ⟨hu₁,hu₂,hq.ha,hq.hb,hd',hs',hq.unstable.le,hq.stable.le,hq.gap,?_⟩
    intro i hi
    rw [hstep i hi]
    refine (hu₃ (x i) (hx' i hi.le)).trans ?_
    have heq := hj'.2.2 (x i).1.1 (x i).1.2 (x i).2.1 (x i).2.2
    rw [hM] at heq
    exact congrArg (fun z => z + u (x i)) heq
  exact good_path hseg hq hM'.le hx'

#print axioms good_path
#print axioms ClockForm.paths
end Closing.Local.Split
