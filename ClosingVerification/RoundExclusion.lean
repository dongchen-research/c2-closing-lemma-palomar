module

public import ClosingVerification.RoundData

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Use single-round errors at a good depth only after the displacement
bound has been established at every preceding depth. -/
noncomputable section
namespace Closing.Window
open DigitsReal Rotation Phase Filter Topology Set
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
variable {M J : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {F : Variation M J} {b θ C : ℝ} {L : ℕ} {x y : Record M J} {f : Tape M J}

open Carry CarryImprovement
variable {A B R Δ ε : ℝ} {p : Rates} {vs : List Visit}

structure LocalRound (F : Variation M J) (A R s Δ : ℝ) (x : Record M J)
    (w v : LinkScalars) : Prop where
  coord : Coordinates s x (centerD w)
  observed : Nonempty (Observed A R s (centerD w) (inc s x) (shift s x))
  central : Nonempty (Central F A s x (centerD w) (weightedD (centerD v)))
  ends : ∀ e, ∃ (y z : ℝ) (i j : Fin 4), |y - digit i| ≤ 2*Δ ∧
    |z - digit j| ≤ 2*Δ ∧ |y - z - v e 0| ≤ Δ
  osc : ∀ e t, |t| ≤ 21/10 → |v e t - v e 0| ≤ Δ

structure Scales (F : Variation M J) (L : ℕ) (A B R Δ ε : ℝ) (p : Rates) : Prop where
  safe : Safe F L (budget A) B p
  separated : Separated Δ
  delta : 0 < Δ
  tiny : 100*Δ < ε
  bounds : 1 ≤ A
  pos : 0 < p.1
  small : p.1 ≤ 1
  margin : p.1 * (A+B) ≤ 2*Δ
  bootstrap : ∀ d b u, Observed A R p.1 d b u → Rounds (roundConstant A) p.1 d b u

/-- Raw estimates for the analyzed orbit. The f i used here are records
of switch parameters, normalized coefficients and scalar remainders.
The w i are the normalized displacements on all four intervals. -/
structure TraceData (F : Variation M J) (L : ℕ) (A B R Δ ε : ℝ) (p : Rates)
    (vs : List Visit) (f : Tape M J) (w : ℕ → LinkScalars) : Prop where
  clocks : ∃ α, |α-1| ≤ p.1^120 ∧ ∀ i, Advance p.1 p.2.1 p.2.2 α (f i) (f (i+1))
  start : ∀ i < L+2, mass (f i) ≤ 1
  initial : SmallLinks ε (w 0)
  bounded : ∀ i, (∀ j < i, mass (f j) ≤ 1) → 0 < (layer vs i).length → f i ∈ box B
  single : ∀ i, (∀ j ≤ i, mass (f j) ≤ 1) → 0 < (layer vs i).length →
    (∀ j ≤ i, SmallLinks ε (w j)) →
    CarryTrace.Circuit (i+1) (layer vs i) ∧ LocalRound F A R p.1 Δ (f i) (w i) (w (i+1))

variable {w : ℕ → LinkScalars}

theorem prefix_bounds (q : Scales F L A B R Δ ε p)
    (h : TraceData F L A B R Δ ε p vs f w) (hv : 0 < vs.length)
    (i : ℕ) (hm : ∀ j < i, mass (f j) ≤ 1) :
    0 < (layer vs i).length ∧ (∀ j ≤ i, SmallLinks ε (w j)) := by
  induction i with
  | zero =>
    exact ⟨hv,fun j hj => by rw [show j = 0 by omega]; exact h.initial⟩
  | succ i ih =>
    have hprev := fun j (hj : j < i) => hm j (by omega)
    obtain ⟨hi,hsmall⟩ := ih hprev
    obtain ⟨hc,hd⟩ := h.single i (fun j hj => hm j (by omega)) hi hsmall
    obtain ⟨c⟩ := hd.central
    have hbox := (h.bounded i hprev hi).2
    have hb : ‖(f i).2‖ ≤ B := by simpa only [Metric.mem_closedBall,dist_zero_right] using hbox
    have herr : ‖err (f i)‖ ≤ B :=
      (norm_snd_le _).trans ((norm_snd_le _).trans hb)
    refine ⟨next_nonempty hi hc,fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl|hj'
    · exact link_improve c q.delta q.tiny q.separated q.pos q.margin herr hd.ends hd.osc
    · exact hsmall j (by omega)

theorem no_cycle_from_rounds (q : Scales F L A B R Δ ε p)
    (h : TraceData F L A B R Δ ε p vs f w) (hv : 0 < vs.length) : False := by
  refine exclude (d := fun i => centerD (w i)) (f := f) q.safe hv
    ⟨q.pos,q.small,(budget_bounds q.bounds).1,h.clocks,h.start,h.bounded,?_⟩
  intro i hi hpos
  obtain ⟨hc,hd⟩ := h.single i hi hpos (prefix_bounds q h hv i
    (fun j hj => hi j hj.le)).2
  obtain ⟨c⟩ := hd.central
  obtain ⟨o⟩ := hd.observed
  exact ⟨hc,hd.coord,central_expansion c q.bounds q.pos q.small hd.coord (q.bootstrap _ _ _ o)⟩

/-- Choose the test length first. All single-round constants and the
regular chart radius are fixed before shrinking s and choosing rates. -/
theorem scales [FiniteDimensional ℝ M] [FiniteDimensional ℝ J]
    (hd : Detect F.A) (hb : 0 < b) (h1 : b < 1) (hθ : Irrational θ)
    (hΔ : 0 < Δ) (he : 100*Δ < ε) (hsep : Separated Δ) :
    ∃ L, 193 ≤ L ∧ ∀ A B R : ℝ, 1 ≤ A → 0 < R →
      ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ u : ℝ × ℝ in 𝓝 (b,θ), Scales F L A B R Δ ε (s,u) := by
  obtain ⟨N,hN,h⟩ := choose hd hb h1 hθ
  refine ⟨N,hN,?_⟩
  intro A B R hA hR
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have ht : ∀ᶠ s : ℝ in 𝓝[>] 0, s*(A+B) ≤ 2*Δ :=
    (((continuous_id.mul continuous_const : Continuous (fun s : ℝ => s*(A+B))).tendsto 0).eventually
      (eventually_le_nhds (by simp [hΔ] : (0:ℝ)*(A+B) < 2*Δ))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h (budget A) B,uniform_rounds hA hR,hpos,hs,ht] with s hu hr hp hl hm
  filter_upwards [hu] with u hu'
  exact ⟨hu',hsep,hΔ,he,hA,hp,hl,hm,hr⟩

#print axioms no_cycle_from_rounds
#print axioms scales
end Closing.Window
