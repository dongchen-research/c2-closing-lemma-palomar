module

public import ClosingVerification.MixedSolve
public import ClosingVerification.CenterNearby

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! A compact unscaled box in the mixed switch coordinates. A single
center and a single perturbation neighborhood work at every scale whose
input stays in this box. -/
noncomputable section
set_option maxHeartbeats 1800000
open Filter Topology Set
open scoped ContDiff
namespace Closing.Mixed
open Center Local Local.Escape Local.Escape.FilterData Global Angular
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s) (C : Frame (nominal a p))

theorem domain (c : Solution a p C) (hu : ∀ᶠ x in 𝓝 0, Joint c.u (nominal a p,x)) :
    ∃ L : Set V, Center.Domain d (nominal a p) (measure C (s^4) c.u) L := by
  let f := nominal a p
  have ht : Tendsto (atZero (s^4)) (𝓝 0) (𝓝 0) := by
    simpa only [atZero_zero] using (atZero_smooth (s^4)).continuous.tendsto 0
  have hb : ∀ᶠ z in 𝓝 (0 : V), RegularAt d (measure C (s^4) c.u) f z := by
    have he := measure_nominal a p C c.branch
    filter_upwards [ht.eventually hu,ht.eventually c.branch,ht.eventually (nearby a p C),
      eventually_eventually_nhds.mpr he] with z hz hq hj hi
    let L : Model → Y := fun x => x.1.2.2.2
    have hL : ContDiff ℝ 2 L := by unfold L; fun_prop
    have h₀ : Joint (fun _ : Global.Diff => atZero (s^4)) (f,z) :=
      Joint.const ((atZero_smooth _).contDiffAt.of_le (by decide))
    have h₂ : Joint C.read (f,c.u f (atZero (s^4) z)) := by
      change c.u f (atZero (s^4) z) = atZero (s^4) z at hq
      rw [hq]; exact hj.1
    have h₃ : Joint (fun _ : Global.Diff => L)
        (f,C.read f (c.u f (atZero (s^4) z))) := Joint.const hL.contDiffAt
    have h : Joint (measure C (s^4) c.u) (f,z) := ((h₀.comp hz).comp h₂).comp h₃
    exact ⟨hi,h.second,h.smooth.mono fun _ h' => ⟨first_diff h',second_diff h'⟩⟩
  obtain ⟨ε,hε,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hb
  exact ⟨_,isCompact_closedBall _ _,convex_closedBall _ _,
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hε),fun _ hx => h hx⟩

structure Verified extends Solution a p C where
  L : Set V
  regular : Center.Domain d (nominal a p) (measure C (s^4) u) L

theorem verified : Nonempty (Verified a p C) := by
  obtain ⟨u,hu,hsol,hi⟩ := (mixed_joint a p C).inverse_nearby (frame_id a p C)
    ((nearby a p C).mono fun _ h => h.2)
  obtain ⟨c⟩ := (centered_family a p C hi hu.self_of_nhds).recenter
  let v : Solution a p C := ⟨u,hu.self_of_nhds,hsol,hi,c⟩
  obtain ⟨L,hL⟩ := domain a p C v hu
  exact ⟨⟨v,L,hL⟩⟩

variable {a p C}
theorem Verified.gate (c : Verified a p C) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ g in 𝓝 (nominal a p), ∀ (t : ℝ) (x : Concrete.V), t ≠ 0 →
      c.recentered.input g t x ∈ c.L → c.recentered.Fits g t x ε → |x.1| ≤ 2 → ‖x.2.1‖ ≤ 2 →
        ‖Global.equations d x‖ ≤ τ :=
  c.recentered.small c.regular hτ

#print axioms verified
#print axioms Verified.gate
end Closing.Mixed
