module

public import Construction
public import ClosingVerification.Short.ShortMain
public import ClosingVerification.ManePoint

@[expose] public section
/-! Keep the very same calibrated plan in the exclusion and in the derivative argument. -/
noncomputable section
open Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option maxHeartbeats 2200000

namespace Closing.Fold
open Local Global Filtration CarryImprovement Window Nominal Nominal.Rows

variable [des : Closing.Design] [fig : Closing.OvalData]
variable {Δ b s σ l R δ A B ε r : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Family d b R s σ l δ K)

private theorem plan_exclusion {p : Rect s} (L : ℕ)
    (tol : Tolerance (equations d) K δ) (hb : 0 < b)
    (ho : OvalBounds A r d.τ)
    (hscale : ∀ᶠ u : ℝ × ℝ in 𝓝 (b,Local.phase),
       Window.Scales d.response L A B r Δ ε (s,u))
    {C : Mixed.Frame (Mixed.nominal a p)} {c : Mixed.Verified a p C}
    (h : Observations a p A B ε c) :
    ∀ᶠ g : Global.Diff in 𝓝 (a.member p).stage.map, Excludes (a.member p).regions.O g := by
  let z := c.recentered.seed (s^4) h.β h.θ h.ratio
  have hn : z (Mixed.nominal a p) = Switch.base b Local.phase := by
    have he := c.recentered.seed_zero (s^4) h.β h.θ h.ratio h.nominal.2.2
    rw [h.nominal.1,h.nominal.2.1] at he
    exact he
  have hv : Tendsto z (𝓝 (Mixed.nominal a p)) (𝓝 (Switch.base b Local.phase)) := by
    rw [← hn]
    exact (c.recentered.seed_cont _ _ _ _ h.varies.1 h.varies.2.1 h.varies.2.2).tendsto
  have hu : Tendsto (fun g => (z g).1) (𝓝 (Mixed.nominal a p)) (𝓝 (b,Local.phase)) :=
    (continuous_fst.tendsto (Switch.base b Local.phase)).comp hv
  have hs := a.scale.pos
  filter_upwards [a.periods p tol,h.bounds,hv.eventually (Switch.initial hs hb L),
    hu.eventually hscale] with g hfil hr hi hu'
  intro y hy n hn' hper
  obtain ⟨vs,_,hov⟩ := hfil y hy n hn' hper
  obtain ⟨t,w,hmark,hbox,hstep⟩ := rounds_of_samples (hr y hy vs hov) ho
  refine Window.no_cycle_from_rounds (f := Switch.trace s (z g) t)
    (w := w) hu' ?_ hov.nonempty
  exact ⟨⟨(z g).2.1,hi.2.1,fun i => Switch.step hi.1 hs i _ _⟩,hi.2.2 t,hmark,hbox,hstep⟩


end Closing.Fold

namespace Closing.Analytic
open Local Global Filtration CarryImprovement Window Fold Fold.Perturb Fold.Nominal Fold.Nominal.Rows

theorem with_plan {P : Diff → Set M → Prop}
    (step : ∀ [_des : Closing.Design] [_fig : Closing.OvalData]
      {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
      {m : Family d b R s σ l δ K} {p : Rect s} (u : Rows.Plan m),
      u.InBox p → SwitchBound d R → P (m.member p).stage.map (m.member p).regions.O) :
    ∃ (f : Diff) (x : M) (O : Set M), Smooth f ∧ Recurrent f x ∧ IsOpen O ∧ x ∈ O ∧
      (∀ᶠ g : Diff in 𝓝 f, Excludes O g) ∧ P f O := by
  obtain ⟨Δ,des,fig,hΔ,he,hsep,⟨d⟩⟩ := construction
  have hn : NearbyInputs d := by
    apply nearby_of_rounds
    apply supply_round_inputs (b := 1/100000) (by norm_num) (by norm_num) hΔ (by linarith)
    filter_upwards with R K _ δ _
    exact supply d (by norm_num) le_rfl R δ K
  obtain ⟨t,ht₀,htest⟩ := StripOrbit.rawLocal (X := Global.M) d (by linarith)
  obtain ⟨b,hb,hb',hr⟩ := hn t ht₀
  obtain ⟨R,hR,hsw,K,hK,ht⟩ := (hr.and ((switch_bound d).and (global_trapping d hb hb'))).exists
  obtain ⟨δ,hδ⟩ := switch_tolerance d.geom (Angular.Sample.smooth_quad d.B d.e).continuous hK
  obtain ⟨A,hA,⟨B,hB⟩,r,ho⟩ := ((hR K hK δ hδ).and
    ((StripStep.uniform_raw d hΔ hb (1/10000) Local.phase).and
      (oval_constants d.τpos d.geom.ovals))).exists
  obtain ⟨L,_,hL⟩ := Window.tail_scales d.detect hb (by linarith) Local.phase_irrational hΔ he hsep
    A B r (by linarith [ho.large]) ho.pos
  obtain ⟨s,hu,hts,hBs,hAs,hplan⟩ := (hL.and
    ((ht δ hδ.1).and (hB.and (hA.and
      (Rows.plans (K := K) (R := R) (δ := δ) d (canonicalArcs d) hb))))).exists
  obtain ⟨σ,hσ,⟨l,hl,hl'⟩,hv⟩ := (hts.and (hAs.and hplan)).exists
  obtain ⟨a⟩ := hσ l hl
  obtain ⟨u⟩ := hv l hl a
  obtain ⟨p,hp⟩ := u.selected
  obtain ⟨C,hy⟩ := hl' a p
  obtain ⟨c⟩ := Mixed.verified a p C
  obtain ⟨o⟩ := clock_readings a (show ClockTest d t from htest)
    (by linarith [u.sizes.small]) (hy c)
  obtain ⟨obs⟩ := observe_of_readings a o (show UniformSamples d b A B (1/10000) s from hBs)
  obtain ⟨x,hx,hrec⟩ := (u.system hp).finite_recurrence hsw
  have hin : a.markerSet ⊆ (a.member p).regions.O := (a.marker_in p).trans (a.common p p)
  exact ⟨(a.member p).stage.map,x,(a.member p).regions.O,
    a.smooth p,hrec,(a.member p).openSet,hin hx,plan_exclusion a L hδ hb ho hu obs,
    step u hp hsw⟩

#print axioms with_plan
end Closing.Analytic

