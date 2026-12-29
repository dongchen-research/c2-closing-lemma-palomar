module

public import ClosingVerification.PerturbImplicitResult
public import ClosingVerification.PerturbRowsLocal
public import ClosingVerification.ScaledSwitch
public import ClosingVerification.StripObservedCapture

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Interface from actual saddle passages to matching one regular cell. -/
noncomputable section
namespace Closing.Fold.Perturb
open Filter Set Topology Function
open LinkRound Nominal Nominal.RoundBox Nominal.Rows Global Local Mixed Filtration StripPeriodic
open StripOrbit Carry StripObserved StripDomain Angular Local.Split
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
variable {Δ b R s σ l δ L P t a h p q τ W ε : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {arc : Nominal.Arcs d} {u₀ : Rect s}
  {C : Frame (nominal m u₀)} {S : ClockSeed m u₀} {F Q : Global.Diff → ℝ}
  {g : Global.Diff} {root : M} {D : Regions M} {i : ℕ} {X : State} {z : Plan m}
  {e : Extension m u₀ C} {c : Verified m u₀ C} {j : Fin 3} {k : Fin 4}
  {x y : Node M} {vs : List Visit}

structure PassageAt (e : Extension m u₀ C) (g : Global.Diff) (S : ClockSeed m u₀)
    (F Q : Global.Diff → ℝ) (c : Verified m u₀ C) (z : Plan m) (W ε : ℝ)
    (i : ℕ) (X : State) (j : Fin 3) (n : Functions e g) : Prop where
  origin : n.o = Center.axis (c.recentered.shift g)
  signed : n.h = (-S.β g)^(i+1)
  first : n.pRate = (F g)^(i+1)
  second : n.qRate = (Q g)^(i+1)
  scale : n.t = z.t^(i+1)
  left : n.L = z.DR X i j.castSucc
  right : n.U = z.DL X i j.succ
  close : let r := level c S g i
    PerturbImplicit.inBox d (System.angles (Window.z r)) (Window.jet r)
      s (Window.U r) (Window.W r) W ε (auxMap (s^4)) n.equations n.output
  trace : ∀ root ∈ (m.member u₀).regions.O, ∀ vs,
    OrbitList (g : M → M) (m.member u₀).regions root vs →
    ∀ y, Retained (g : M → M) (m.member u₀).regions i root y (i+1,i+1) →
      let u := traceP C g y
      let w := traceQ C g y (i+1,i+1)
      n.P ((u 0).1,(u (i+1)).2) = ((u (i+1)).1,(u 0).2) ∧
      n.Q ((w 0).1,(w (i+1)).2) = ((w (i+1)).1,(w 0).2)

def Supplied (e : Extension m u₀ C) (g : Global.Diff) (S : ClockSeed m u₀)
    (F Q : Global.Diff → ℝ) (c : Verified m u₀ C) (z : Plan m) (W ε : ℝ) : Prop :=
  ∀ i, Switch.magnitude s i (c.recentered.seed (s^4) S.β S.θ S.ratio g) ≤ 1 →
  ∀ X : State, (∀ j, ‖X.DL j‖ ≤ z.κ-2*z.radius i) →
    (∀ j, ‖X.DR j‖ ≤ z.κ-2*z.radius i) → ∀ j : Fin 3,
      ∃ n : Functions e g, PassageAt e g S F Q c z W ε i X j n

def Supply (d : Switch.Data Δ) (b R δ : ℝ) (K : Set Concrete.V) : Prop :=
  ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ W ε : ℝ, 1 ≤ W → 0 < ε →
    ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0, ∃ l ∈ Ioo 0 σ,
    ∀ (m : Family d b R s σ l δ K) (u : Rect s)
      (C : Frame (nominal m u)) (S : ClockSeed m u) (F Q : Global.Diff → ℝ) (t : ℝ),
      0 < t → Values m u C S F Q t → ∀ z : Plan m, Shared z →
      z.κ = κ → z.v = κ/4 → z.t = s^4/512 → z.a = 12*s^4 →
      ∀ c : Verified m u C, ∃ e : Extension m u C, ∀ᶠ g : Global.Diff in 𝓝 (nominal m u),
        Captures e g ∧ Supplied e g S F Q c z W ε

end Closing.Fold.Perturb
