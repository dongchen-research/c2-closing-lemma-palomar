module

public import ClosingVerification.PerturbRowsOrbit

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Realize the first links on the actual moving frames. -/
noncomputable section
open Filter Set Topology Function
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox Nominal.Rows Global Local Mixed Filtration StripPeriodic
open StripOrbit Carry StripObserved
set_option maxHeartbeats 1800000

variable {Δ b R s σ l δ L P t a h p q τ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {arc : Nominal.Arcs d} {u₀ : Rect s}
  {C : Frame (nominal m u₀)} {S : ClockSeed m u₀} {F Q : Global.Diff → ℝ}
  {g : Global.Diff} {root : M} {D : Regions M} {i : ℕ} {X : State} {z : Plan m}
  {e j : Fin 4} {x y : Node M} {vs : List Visit}


theorem mark_drift (z : Plan m) (w : StripMark.Solution m u₀ C)
    (v : Values m u₀ C S F Q h) :
    ∀ᶠ g : Global.Diff in 𝓝 (nominal m u₀), ∀ j,
      ‖(w.row z F Q g).DL j‖ ≤ z.κ-2*z.radius 0 ∧
      ‖(w.row z F Q g).DR j‖ ≤ z.κ-2*z.radius 0 := by
  apply eventually_all.mpr
  intro j
  let f := nominal m u₀
  let w₀ := RoundBox.base (s^4) j
  have hc : ContinuousAt (fun g => (g,w₀)) f := continuousAt_id.prodMk continuousAt_const
  have hL : ContinuousAt (fun g => ‖(w.row z F Q g).DL j‖) f :=
    (((w.q_regular z Q v.cq w₀).value.comp (x := f) (f := fun g => (g,w₀)) hc).sub
      (continuousAt_const (y := ((Local.e,0) : Right)))).norm
  have hR : ContinuousAt (fun g => ‖(w.row z F Q g).DR j‖) f :=
    (((w.p_regular z Q v.cq w₀).value.comp (x := f) (f := fun g => (g,w₀)) hc).sub
      (continuousAt_const (y := ((1,0) : Left)))).norm
  have he : 0 < z.κ-2*z.radius 0 := by
    simp only [Plan.radius,pow_zero,mul_one]
    linarith [z.vsmall]
  have hh : w.row z F Q f = z.mark u₀.val := w.row_zero z F Q v.np v.nq
  exact (hL.eventually (ge_mem_nhds (by simp only [hh,Plan.mark,norm_zero];exact he))).and
    (hR.eventually (ge_mem_nhds (by simp only [hh,Plan.mark,norm_zero];exact he)))

theorem mark_connected (z : Plan m) (w : StripMark.Solution m u₀ C)
    (hq : 0 < Q g)
    (hf : Fast C g D root z.t) (hx : Kept (g : M → M) D 0 root x)
    (hy : Kept (g : M → M) D 0 root y) (he : Edge (g : M → M) D 0 x y)
    (h₁ : w.src g (StripMark.ends (C.Q g (Local.Escape.recover true y.1)) (atEntry C g y)) =
      C.Q g (Local.Escape.recover true y.1))
    (h₂ : w.dst g (StripMark.ends (C.Q g (Local.Escape.recover true y.1)) (atEntry C g y)) =
      atEntry C g y)
    (hj : |(actual C g (Q g) z.t 0 x y).1-Tuning.center (s^4) j| ≤ RoundBox.radius (s^4) j) :
    Connected C g z (F g) (Q g) 0 (w.row z F Q g) x y j := by
  let a := actual C g (Q g) z.t 0 x y
  have ha : a ∈ bset (s^4) j := ⟨hj,hf.bound z.tpos hx hy⟩
  have hh : atExit C g x = C.Q g (Local.Escape.recover true y.1) := by
    rw [atExit,Gap.first he]
  have hm : StripMark.scaled z.t Q g a = StripMark.ends (atExit C g x) (atEntry C g y) := by
    simp only [StripMark.scaled,a,actual,leave,Nat.zero_add,pow_one,mul_div_cancel₀ _ hq.ne',
      smul_inv_smul₀ z.tpos.ne']
    rfl
  rw [← hh,← hm] at h₁ h₂
  obtain ⟨hl,hr⟩ := w.decode z F Q g ha
  refine ⟨ha,?_,?_,?_⟩
  · change 1-(w.dst g (StripMark.scaled z.t Q g a)).1.2.2.1/F g =
      1-(atEntry C g y).1.2.2.1/(F g)^(0+1)
    rw [h₂,pow_one]
  · rw [hl,StripMark.Solution.qStable,h₁]
  · rw [hr,StripMark.Solution.pStable,h₂]

theorem mark_state (z : Plan m) (w : StripMark.Solution m u₀ C)
    (hw : StripMark.Covers m u₀ C w) (v : Values m u₀ C S F Q h) :
    ∀ᶠ g : Global.Diff in 𝓝 (nominal m u₀), ∀ root ∈ (m.member u₀).regions.O, ∀ vs,
    OrbitList (g : M → M) (m.member u₀).regions root vs →
    Fast C g (m.member u₀).regions root z.t →
    StateAt C g (m.member u₀).regions root z (F g) (Q g) 0 (w.row z F Q g) := by
  obtain ⟨_,_,_,hc⟩ := hw
  filter_upwards [mark_drift z w v,hc,Fold.rate_near m.scale.pos v.nq v.cq]
    with g hd hc' hq root hr vs ho hf
  refine ⟨fun j => (hd j).1,fun j => (hd j).2,?_⟩
  intro x y hx hy he j hj
  obtain ⟨_,_,h₁,h₂⟩ := hc' y.1 (StripMark.from_retained m u₀ hr ho hy)
  exact mark_connected z w hq.1 hf hx hy he h₁ h₂ hj

#print axioms mark_state
end Closing.Fold.Perturb
