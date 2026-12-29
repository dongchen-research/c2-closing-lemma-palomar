module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
/-! A local fixed point with continuous dependence at the nominal parameter.
The parameter has only a topology, so this applies to the full C² space. -/
noncomputable section
open Function Set Filter Topology Metric
open scoped NNReal
namespace Closing.Center

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : Type} [TopologicalSpace P] {p : P}

theorem local_fixed (f : P → E → E) (hf : f p 0 = 0)
    (hc : ContinuousAt (fun q => f q 0) p)
    (hd : ∀ᶠ z : P × E in 𝓝 (p,0), DifferentiableAt ℝ (f z.1) z.2 ∧
      ‖fderiv ℝ (f z.1) z.2‖ ≤ 1/2) :
    ∃ u : P → E, u p = 0 ∧ ContinuousAt u p ∧
      ∀ᶠ q in 𝓝 p, f q (u q) = u q ∧ ‖u q‖ ≤ 2 * ‖f q 0‖ := by
  classical
  obtain ⟨W,hw,V,hv,h⟩ := mem_nhds_prod_iff.mp hd
  obtain ⟨r,hr,hv'⟩ := nhds_basis_closedBall.mem_iff.mp hv
  have ht : ∀ᶠ q in 𝓝 p, ‖f q 0‖ < r/2 :=
    hc.norm.eventually (gt_mem_nhds (by simp [hf,hr]))
  have hex : ∀ᶠ q in 𝓝 p, ∃ x, f q x = x ∧ ‖x‖ ≤ 2 * ‖f q 0‖ := by
    filter_upwards [hw,ht] with q hq hq'
    let K := closedBall (0 : E) r
    have hd' (x : E) (hx : x ∈ K) :
        DifferentiableAt ℝ (f q) x ∧ ‖fderiv ℝ (f q) x‖ ≤ 1/2 :=
      h (show (q,x) ∈ W ×ˢ V from ⟨hq,hv' hx⟩)
    have hl : LipschitzOnWith (1/2 : ℝ≥0) (f q) K :=
      (convex_closedBall _ _).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun x hx => (hd' x hx).1) (fun x hx => by exact_mod_cast (hd' x hx).2)
    have h₀ : (0 : E) ∈ K := mem_closedBall_self hr.le
    have he (x : E) (hx : x ∈ K) : ‖f q x‖ ≤ ‖x‖/2 + ‖f q 0‖ := by
      have hh := hl.norm_sub_le hx h₀
      simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,sub_zero] at hh
      linarith [norm_le_norm_sub_add (f q x) (f q 0)]
    have hm : MapsTo (f q) K K := by
      intro x hx
      have hy := he x hx
      rw [mem_closedBall,dist_zero_right] at hx ⊢
      linarith
    have hf' : ContractingWith (1/2 : ℝ≥0) (MapsTo.restrict (f q) K K hm) :=
      ⟨by norm_num,fun x y => hl x.property y.property⟩
    obtain ⟨x,hx,hfx,_⟩ := ContractingWith.exists_fixedPoint'
      isClosed_closedBall.isComplete hm hf' h₀ (edist_ne_top _ _)
    refine ⟨x,hfx,?_⟩
    have hh := he x hx
    rw [show f q x = x from hfx] at hh
    linarith
  let u (q : P) := if hq : ∃ x, f q x = x ∧ ‖x‖ ≤ 2 * ‖f q 0‖ then hq.choose else 0
  have hu : ∀ᶠ q in 𝓝 p, f q (u q) = u q ∧ ‖u q‖ ≤ 2 * ‖f q 0‖ := by
    filter_upwards [hex] with q hq
    simp only [u,dite_eq_left hq]
    exact hq.choose_spec
  have hp : u p = 0 := by simpa [hf] using hu.self_of_nhds.2
  refine ⟨u,hp,?_,hu⟩
  unfold ContinuousAt
  rw [hp]
  apply squeeze_zero_norm' (hu.mono fun _ hh => hh.2)
  simpa [hf,Pi.mul_def] using ((continuousAt_const (y := (2 : ℝ))).mul hc.norm).tendsto

#print axioms local_fixed
end Closing.Center

