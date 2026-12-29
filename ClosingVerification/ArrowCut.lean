module

public import ClosingVerification.StrictArrow
public import ClosingVerification.FixedCenter

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Global extensions of the actual forward formulas and the pulled-back
inverse formulas on common compact windows around periodic segments. -/
noncomputable section
open scoped Manifold ContDiff NNReal
open Filter Set Topology
namespace Closing.Local.Escape.FilterData
open Angular Global Filtration Saddle Center
set_option maxHeartbeats 1350000

variable {s : Formulas} {H : Base ≃ₘ[ℝ] Base}
    {C : Fin 4 → Collar} {R : ℝ} {E : Sample.OutputEquiv}
    {K : Set Concrete.V} {δ : ℝ} (d : FilterData Fold.box s H C R E K δ)

def deviations (g : Global.Diff) (u : Global.Diff → Model → Model) : Prop :=
  RegularAt g u ∧ u g = 0 ∧ ∃ ε : Global.Diff → ℝ≥0,
    Tendsto (fun q => (ε q : ℝ)) (𝓝 g) (𝓝 0) ∧ ε g = 0 ∧
    ∀ᶠ q in 𝓝 g, Errors (u q) (ε q)

theorem forward_cut (a : Fold.Built s.rates H C) (i : Fin 4)
    {L : Set Model} (hc : IsCompact L) (hm : L ⊆ inner s R i) :
    ∃ u, deviations d.stage.map u ∧
      ∀ g x, x ∈ L → s.step i x + u g x = localMap (source i) (target i) g x := by
  have he (x : Model) (hx : x ∈ inner s R i) :
      d.stage.map (chart (source i) x) = chart (target i) (s.step i x) :=
    (d.local_step a i x hx).self_of_nhds
  have hs : ContDiff ℝ 2 (s.step i) :=
    (contMDiff_iff_contDiff.mp (s.step i).contMDiff).of_le (by simp)
  have hn : EqOn (localMap (source i) (target i) d.stage.map) (s.step i) (inner s R i) := by
    intro x hx
    change recover _ (d.stage.map (chart (source i) x)) = _
    rw [he x hx,recover_chart]
  have hj (x : Model) (hx : x ∈ inner s R i) :
      Joint (localMap (source i) (target i)) (d.stage.map,x) :=
    joint_chart _ _ _ _ (by rw [he x hx]; exact chart_north _ _)
  obtain ⟨u,ε,hj',h₀,hε,h₀',hu,h⟩ :=
    arrow_cut hc (inner_open _ _ _) (inner_convex _ _ _) hm hs hj hn
  exact ⟨u,⟨hj',h₀,ε,hε,h₀',hu⟩,h⟩

theorem backward_cut (a : Fold.Built s.rates H C) (i : Fin 4)
    {L : Set Model} (hc : IsCompact L) (hm : L ⊆ inner s R i) :
    ∃ u, deviations (reverseDiff d.stage.map) u ∧
      ∀ g x, x ∈ L → x + u g x = localMap (target i) (source i) g (s.step i x) := by
  let g₀ := reverseDiff d.stage.map
  let f := fun g x => localMap (target i) (source i) g (s.step i x)
  have he (x : Model) (hx : x ∈ inner s R i) :
      g₀ (chart (target i) (s.step i x)) = chart (source i) x := by
    apply d.stage.map.homeo.injective
    rw [show d.stage.map.homeo (g₀ (chart (target i) (s.step i x))) = _ from
      d.stage.map.homeo.apply_symm_apply (chart (target i) (s.step i x))]
    exact (d.local_step a i x hx).self_of_nhds.symm
  have hs : ContDiff ℝ 2 (s.step i) :=
    (contMDiff_iff_contDiff.mp (s.step i).contMDiff).of_le (by simp)
  have hn : EqOn (f g₀) id (inner s R i) := by
    intro x hx
    change recover _ (g₀ (chart (target i) (s.step i x))) = x
    rw [he x hx,recover_chart]
  have hj (x : Model) (hx : x ∈ inner s R i) : Joint f (g₀,x) := by
    have hl := joint_chart (target i) (source i) (s.step i x) g₀
      (by rw [he x hx]; exact chart_north _ _)
    exact (Joint.const (P := Global.Diff) (b := (g₀,x)) hs.contDiffAt).comp hl
  obtain ⟨u,ε,hj',h₀,hε,h₀',hu,h⟩ :=
    arrow_cut hc (inner_open _ _ _) (inner_convex _ _ _) hm contDiff_id hj hn
  exact ⟨u,⟨hj',h₀,ε,hε,h₀',hu⟩,h⟩


/-- All the times of every such orbit are covered by a single family
of extended maps. The inverse formula is pulled back by the fixed step. -/
theorem periodic_extensions (a : Fold.Built s.rates H C) (hr : 0 < R) :
    ∃ u v : Fin 4 → Global.Diff → Model → Model,
      (∀ i, deviations d.stage.map (u i)) ∧
      (∀ i, deviations (reverseDiff d.stage.map) (v i)) ∧
      ∀ᶠ g : Global.Diff in 𝓝 d.stage.map, ∀ x ∈ d.regions.O,
        ∀ N, 0 < N → Function.IsPeriodicPt (g : M → M) N x →
        ∀ n i, d.regions.side (g^[n] x) = source i →
          d.regions.side (g (g^[n] x)) = target i →
          ∃ z ∈ inner s R i, ∃ w ∈ inner s R i,
            chart (source i) z = g^[n] x ∧ chart (target i) (s.step i w) = g (g^[n] x) ∧
            s.step i z + u i g z = s.step i w ∧ w + v i (reverseDiff g) w = z := by
  obtain ⟨L,hl,_,hi,hw⟩ := d.periodic_windows a hr
  choose u hu hu' using fun i => d.forward_cut a i (hl i) (hi i)
  choose v hv hv' using fun i => d.backward_cut a i (hl i) (hi i)
  refine ⟨u,v,hu,hv,?_⟩
  filter_upwards [hw] with g hg
  intro x hx N hn hper n i hs ht
  obtain ⟨⟨z,hz,h₁⟩,⟨_,⟨w,hw',rfl⟩,h₂⟩⟩ := hg x hx N hn hper n i hs ht
  refine ⟨z,hi i (interior_subset hz),w,hi i (interior_subset hw'),h₁,h₂,?_,?_⟩
  · rw [hu' i g _ (interior_subset hz)]
    change recover (target i) (g (chart (source i) z)) = _
    rw [h₁,← h₂,recover_chart]
  · rw [hv' i (reverseDiff g) _ (interior_subset hw')]
    change recover (source i) (g.homeo.symm (chart (target i) (s.step i w))) = z
    rw [h₂,Homeomorph.symm_apply_apply,← h₁,recover_chart]

#print axioms periodic_extensions

#print axioms forward_cut
#print axioms backward_cut
end Closing.Local.Escape.FilterData
