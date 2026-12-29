module

public import ClosingVerification.Short.TailScales
public import ClosingVerification.Short.FiniteRecurrence
public import ClosingVerification.DataSupply
public import ClosingVerification.PerturbImplicitMain

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A proof of Theorem 1.1 using only finite unfoldings, with no branch limit.
The switch uses angular rigidity. A limit at the first
failure controls perturbations, and finite segments give recurrence. -/
noncomputable section
open Filter Topology Set
set_option maxHeartbeats 2200000

namespace Closing.Unfold
variable {X Z : Type} {K : Set X} {f : X → X} {read : Z → X}
    {R : Step Z} {x y : Z} {i t : ℕ}

/-- Concatenation needs only the finite joining equations. -/
theorem Chain.finite_segments (h : Chain R i t x y)
    (ha : ∀ n a b, R n a b → f^[gap n] (read a) = read b)
    (hk : ∀ n a b, R n a b → read a ∈ K) :
    f^[t] (read x) = read y ∧
    ∃ I : Finset ℕ, (∀ j ∈ I, j < t ∧ f^[j] (read x) ∈ K) ∧ I.card = i := by
  induction h with
  | refl => exact ⟨rfl, ∅, by simp, rfl⟩
  | @one n x y r =>
    exact ⟨ha n _ _ r,{0},
      by simpa only [Finset.mem_singleton, forall_eq, Function.iterate_zero_apply]
        using And.intro (show 0 < gap n by unfold gap; omega) (hk n x y r), rfl⟩
  | @add a b s u x y z h g ih ig =>
    obtain ⟨hs,I,hI,hcI⟩ := ih
    obtain ⟨hu,J,hJ,hcJ⟩ := ig
    let e : ℕ ↪ ℕ := ⟨fun j => j+s, fun _ _ he => Nat.add_right_cancel he⟩
    have hd : Disjoint I (J.map e) := by
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj'
      have hks : k+s < s := (hI _ hj).1
      omega
    refine ⟨by rw [Nat.add_comm s u,Function.iterate_add_apply,hs,hu],I ∪ J.map e,?_,
      by rw [Finset.card_union_of_disjoint hd, Finset.card_map,hcI,hcJ]⟩
    intro j hj
    rcases Finset.mem_union.mp hj with hj|hj
    · exact ⟨lt_of_lt_of_le (hI j hj).1 (Nat.le_add_right _ _), (hI j hj).2⟩
    obtain ⟨k,hk',rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨hk'',hm⟩ := hJ k hk'
    change k+s < s+u ∧ f^[k+s] (read x) ∈ K
    rw [Function.iterate_add_apply,hs]
    exact ⟨by omega,hm⟩

end Closing.Unfold

namespace Closing.Fold
open Local Global Angular LinkRound Unfold
variable {Δ b s σ l R δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {a : Family d b R s σ l δ K} {p : Rect s}

/-- At each depth take just the first child and its outgoing passage. -/
theorem Family.CellSystem.segments (c : a.CellSystem p) (hb : SwitchBound d R) :
    FiniteVisits.Segments ((a.member p).stage.map : Global.M → Global.M)
      a.markerSet (3/14) := by
  let read := chart true ∘ a.visit c.t
  let rel := c.level.relation (value c.B)
  have hj : c.tree.Joins rel := c.level.joins (value c.B)
  have ha : ∀ n u v, rel n u v → (a.member p).stage.map^[gap n] (read u) = read v := by
    rintro n u v ⟨j,i,x,y,h,rfl,rfl⟩
    exact (a.member p).stage.follow (a.passage_path p (c.glue hb n j i x y h))
  have hk : ∀ n u v, rel n u v → read u ∈ a.markerSet := by
    rintro n u v ⟨j,i,x,y,h,rfl,rfl⟩
    exact ⟨_,a.read_marker c.pos c.small (c.bottom_bounds n _ x).2,rfl⟩
  intro n
  obtain ⟨w⟩ := c.some.to_subtype
  obtain ⟨_,I,hI,hc⟩ := (c.tree.left_run hj n 1 w).finite_segments ha hk
  refine ⟨returnTime n,_,I,by unfold returnTime gap; omega,hI,?_⟩
  have he : (3:ℝ)*↑(returnTime n)+2=14*↑(4^n:ℕ) := by exact_mod_cast returnTime_eq n
  rw [hc]
  linarith

theorem Family.CellSystem.finite_recurrence (c : a.CellSystem p) (hb : SwitchBound d R) :
    ∃ x ∈ a.markerSet, Recurrent (a.member p).stage.map x :=
  FiniteVisits.recurrence (a.member p).stage.map.homeo.continuous
    (a.compact_marker p) (by norm_num : (0:ℝ) < 3/14) (c.segments hb)

end Closing.Fold

/-! The local input and exclusion steps are included to give a direct
statement without invoking any earlier closing theorem. -/
namespace Closing.Fold
open Local Global Filtration CarryImprovement Window
variable {Δ b s σ l R δ A B ε r : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Family d b R s σ l δ K)

private theorem finite_exclusion {p : Rect s} (L : ℕ)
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

/-- Retain the compact set and the quantitative finite visit bound for
Corollary 1.2, for the very same map and open set as in Theorem 1.1. -/
def MarkedStatement : Prop :=
  ∃ (f : Diff) (x : M) (O K : Set M),
    Smooth f ∧ Recurrent f x ∧ IsOpen O ∧ x ∈ O ∧
    (∀ᶠ g : Diff in 𝓝 f, Excludes O g) ∧
    IsCompact K ∧ K ⊆ O ∧ FiniteVisits.Segments (f : M → M) K (3/14)

private theorem finite_local (hΔ : 0 < Δ) (he : 100*Δ < ε)
    (hsep : CarryImprovement.Separated Δ) (h : LocalInputs d ε) : MarkedStatement := by
  obtain ⟨b,hb,hb',hr⟩ := h
  obtain ⟨R,hR,hsw,K,hK,ht⟩ := (hr.and ((switch_bound d).and (global_trapping d hb hb'))).exists
  obtain ⟨δ,hδ⟩ := switch_tolerance d.geom (Angular.Sample.smooth_quad d.B d.e).continuous hK
  obtain ⟨A,hA,⟨B,hB⟩,r,ho⟩ := ((hR K hK δ hδ).and
    ((StripStep.uniform_raw d hΔ hb ε Local.phase).and
      (oval_constants d.τpos d.geom.ovals))).exists
  obtain ⟨L,_,hL⟩ := Window.tail_scales d.detect hb (by linarith) Local.phase_irrational hΔ he hsep
    A B r (by linarith [ho.large]) ho.pos
  obtain ⟨s,hs,hu,hts,hBs,hAs⟩ := (Global.small.and
    (hL.and
      ((ht δ hδ.1).and (hB.and hA)))).exists
  obtain ⟨σ,hσ,l,hl,hl'⟩ := (hts.and hAs).exists
  obtain ⟨a⟩ := hσ l hl
  obtain ⟨v⟩ := hl' a
  have hspos := a.scale.pos
  obtain ⟨q,hq,good⟩ := Tuning.select_chain hs v.scalar v.ok
    (fun p hp => ⟨by rw [(v.mark p hp).1]; exact first_formula hspos p,(v.mark p hp).2⟩)
    v.cont (by
      intro n p hp
      obtain ⟨j,k⟩ := v.localStep n p hp
      exact ⟨LinkRound.Data.advance j,k⟩)
  let p : Rect s := ⟨q,hq⟩
  obtain ⟨⟨m⟩,C,hy⟩ := v.limits p good
  obtain ⟨c⟩ := Mixed.verified a p C
  obtain ⟨o⟩ := hy c
  obtain ⟨obs⟩ := observe_of_readings a o (show UniformSamples d b A B ε s from hBs)
  obtain ⟨x,hx,hrec⟩ := m.finite_recurrence hsw
  have hin : a.markerSet ⊆ (a.member p).regions.O := (a.marker_in p).trans (a.common p p)
  exact ⟨(a.member p).stage.map,x,(a.member p).regions.O,a.markerSet,
    a.smooth p,hrec,(a.member p).openSet,hin hx,finite_exclusion a L hδ hb ho hu obs,
    a.compact_marker p,hin,m.segments hsw⟩

end Closing.Fold

namespace Closing
open Fold Fold.Perturb

theorem Analytic.marked_from_switch
    {Δ : ℝ} (hΔ : 0 < Δ) (he : 100*Δ < 1/10000)
    (hsep : CarryImprovement.Separated Δ) (d : Switch.Data Δ) : Fold.MarkedStatement := by
  apply finite_local hΔ he hsep (d := d)
  apply local_inputs_of_strip (by linarith)
  apply strip_of_nearby
  apply nearby_of_rounds
  apply supply_round_inputs (b := 1/100000) (by norm_num) (by norm_num) hΔ (by linarith)
  filter_upwards with R K _ δ _
  exact supply d (by norm_num) le_rfl R δ K

theorem Analytic.from_switch
    {Δ : ℝ} (hΔ : 0 < Δ) (he : 100*Δ < 1/10000)
    (hsep : CarryImprovement.Separated Δ) (d : Switch.Data Δ) : Global.Statement := by
  obtain ⟨f,x,O,_,hf,hx,ho,hm,he,_⟩ := Analytic.marked_from_switch hΔ he hsep d
  exact ⟨f,hf,x,hx,O,ho,hm,he⟩

#print axioms Fold.Family.CellSystem.segments
#print axioms Fold.Family.CellSystem.finite_recurrence
#print axioms Analytic.from_switch
end Closing


