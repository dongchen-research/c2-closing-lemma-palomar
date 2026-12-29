module

public import ClosingVerification.PerturbRowsPlace
public import ClosingVerification.StripObservedRows

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Realization of all levels from correct individual cells. -/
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


variable {k : Scale arc s L P} {seed : Switch.Seed} {B : ℝ}

def CellsOK (k : Scale arc s L P) (C : Frame (nominal m u₀)) (g : Global.Diff)
    (D : Regions M) (root : M) (z : Plan m) (p q : ℝ) (seed : Switch.Seed) : Prop :=
  ∀ i, Switch.magnitude s i seed ≤ 1 →
    let r := Switch.atLevel s seed i 0
    ∀ X : State, (∀ j, ‖X.DL j‖ ≤ z.κ-2*z.radius i) →
      (∀ j, ‖X.DR j‖ ≤ z.κ-2*z.radius i) → ∀ E J : Perturb.Arcs,
      PerturbArc.Central arc s (Window.U r) (Window.W r) k.τ k.C k.H k.W P
        (Window.z r) (Window.jet r) E J →
      let f := PerturbArc.family arc s (Window.U r) (Window.W r) E J
      Low s k.τ (shiftBound k.A) k.H k.B f →
      ∃ G : CellsAt, (∀ i j, Estimate (s^4) k.τ (error s) f i j (G j i)) ∧
        Accurate C g D root z X p q L k.H k.τ r i G

def Gates (d : Switch.Data Δ) (C : Frame (nominal m u₀)) (g : Global.Diff)
    (D : Regions M) (root : M) (p q B L : ℝ) (seed : Switch.Seed) : Prop :=
  ∀ i, Switch.magnitude s i seed ≤ 1 →
    let x := Switch.atLevel s seed i 0
    PreciseAt d (g : M → M) D root (readings C g) s p q B L (Window.U x) (Window.W x) i

theorem CellsOK.physical (h : CellsOK k C g D root z p q seed)
    (ho : OrbitList (g : M → M) D root vs)
    (hp : Parameters s p q z.t z.a) (hΔ : 2*Δ ≤ 1/1024)
    (hm : Gates d C g D root p q B L seed) (hf : Fast C g D root z.t)
    (hz : StateAt C g D root z p q 0 X) :
    Physical k p q z.t z.a z.radius seed (g : M → M) D root vs (readings C g) X := by
  refine physical_of_realized ho hp hΔ hm (StateAt C g D root z p q) hz
    (fun _ _ hh => hh.realized) ?_
  intro i Y hy _ hi _ hd r _ E J hc f hl
  obtain ⟨G,hg,ha⟩ := h i hi Y hy.left hy.right E J hc hl
  refine ⟨G,hg,?_⟩
  intro ht
  have hr : Window.mass r ≤ 1 := by
    change Window.mass (Switch.trace s seed (fun _ => 0) i) ≤ 1
    rwa [Switch.mass_eq]
  apply hy.next hd hf ht
  intro e x y u
  have hu := hd.measured (hm i hi) u
  exact ⟨hu.left,hy.assigned hd ht hr hu ha⟩

def Solved (k : Scale arc s L P) (z : Plan m) (C : Frame (nominal m u₀))
    (S : ClockSeed m u₀) (F Q : Global.Diff → ℝ) : Prop :=
  ∀ c : Verified m u₀ C, ∀ᶠ g : Global.Diff in 𝓝 (nominal m u₀),
    ∀ root ∈ (m.member u₀).regions.O, ∀ vs,
      OrbitList (g : M → M) (m.member u₀).regions root vs →
      Fast C g (m.member u₀).regions root z.t ∧
      CellsOK k C g (m.member u₀).regions root z (F g) (Q g)
        (c.recentered.seed (s^4) S.β S.θ S.ratio g)

theorem Solved.complete (h : Solved k z C S F Q)
    (hΔ : 2*Δ ≤ 1/1024) (v : Values m u₀ C S F Q t)
    (hp : PreciseVisits m u₀ C S F Q B L) : Complete k z C S F Q := by
  intro w hw c
  filter_upwards [h c,hp c,mark_state z w hw v] with g hg hh hs hpar _ root hx vs ho
  obtain ⟨hf,hc⟩ := hg root hx vs ho
  exact hc.physical ho hpar hΔ (B := B) (hh root hx vs ho) hf (hs root hx vs ho hf)

theorem Solved.rounds (h : Solved k z C S F Q) (hz : Shared z)
    (hΔ : 2*Δ ≤ 1/1024) (v : Values m u₀ C S F Q t)
    (hp : PreciseVisits m u₀ C S F Q B L) : Fold.Rounds m u₀ C S F Q P :=
  (h.complete hΔ v hp).rounds hz v

#print axioms CellsOK.physical
#print axioms Solved.rounds
end Closing.Fold.Perturb
