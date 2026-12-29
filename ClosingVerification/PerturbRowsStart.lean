module

public import ClosingVerification.PerturbRowsRule
public import ClosingVerification.StripMarkRows

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Start the perturbed construction at the solved mark, restricting
the weak rates on a common neighborhood for all depths. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox Nominal.Rows Global Local Mixed Filtration StripPeriodic
set_option maxHeartbeats 1600000

variable {Δ b R s σ l δ L P t a h : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {arc : Nominal.Arcs d} {p : Rect s}
  {C : Frame (nominal m p)} {S : ClockSeed m p} {F Q : Global.Diff → ℝ}

theorem weak_rates {M : Type} [TopologicalSpace M] {P Q : M → ℝ} {x : M}
    (hs : 0 < s) (hp : P x = s^4) (hq : Q x = s^4)
    (cp : ContinuousAt P x) (cq : ContinuousAt Q x)
    (ht : 0 ≤ t) (ht' : 512*t ≤ s^4) (ha : 12*s^4 ≤ a) :
    ∀ᶠ y in 𝓝 x, Parameters s (P y) (Q y) t a := by
  have hr := pow_pos hs 4
  have h₁ : ContinuousAt (fun y => |P y/s^4-1|) x := by fun_prop
  have h₂ : ContinuousAt (fun y => |Q y/s^4-1|) x := by fun_prop
  have h₃ : ContinuousAt (fun y => |s^4/P y-1|) x := by
    have hn : P x ≠ 0 := by rw [hp];exact hr.ne'
    fun_prop
  have hh : |s^4/s^4-1| = 0 := by rw [div_self hr.ne',sub_self,abs_zero]
  have hpr : ∀ᶠ y in 𝓝 x, |P y/s^4-1| ≤ s^4/2 :=
    h₁.eventually (ge_mem_nhds (by dsimp only;rw [hp,hh]; positivity))
  have hqr : ∀ᶠ y in 𝓝 x, |Q y/s^4-1| ≤ s^4/2 :=
    h₂.eventually (ge_mem_nhds (by dsimp only;rw [hq,hh]; positivity))
  have hf : ∀ᶠ y in 𝓝 x, |s^4/P y-1| ≤ s^6 :=
    h₃.eventually (ge_mem_nhds (by dsimp only;rw [hp,hh]; positivity))
  have hw : ∀ᶠ y in 𝓝 x, |Q y/s^4-1| ≤ s^6 :=
    h₂.eventually (ge_mem_nhds (by dsimp only;rw [hq,hh]; positivity))
  filter_upwards [hpr,hqr,hf,hw] with y h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₄,h₃,ht,ht',ha⟩

structure Shared (z : Plan m) : Prop where
  fast : 512*z.t ≤ s^4
  stable : 12*s^4 ≤ z.a
  σsmall : m.r.σ*z.t < z.v
  lam_small : m.r.lam*z.t < z.v
  sensitivity : z.η = Perturb.sensitivity s
  error : z.ε = Perturb.error s

theorem shared (arc : Nominal.Arcs d) (hb : 0 < b) (R δ : ℝ) (K : Set Concrete.V) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ l ∈ Ioo 0 σ,
      ∀ m : Family d b R s σ l δ K, ∃ z : Plan m, Shared z := by
  filter_upwards [plans (R := R) (δ := δ) (K := K) d arc hb] with s hs
  filter_upwards [hs] with σ hσ l hl m
  obtain ⟨z,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hσ l hl m
  exact ⟨z,h₁,h₂,h₃,h₄,h₅,h₆⟩

variable {z : Plan m}

theorem start (u : Scale arc s L P) (hz : Shared z)
    (w : StripMark.Solution m p C) (v : Values m p C S F Q h) :
    ∀ᶠ g in 𝓝 (nominal m p), Parameters s (F g) (Q g) z.t z.a ∧
      Valid (w.row z F Q g) s u.D ∧ scalar (w.row z F Q g) = w.initial F Q g := by
  filter_upwards [weak_rates m.scale.pos v.np v.nq v.cp v.cq z.tpos.le hz.fast hz.stable,
    w.row_start z F Q u.large v.np v.nq v.cp v.cq hz.σsmall hz.lam_small] with g hg hv
  exact ⟨hg,⟨fun j => (hv j).1,fun j => (hv j).2⟩,funext (w.row_scalar z F Q g)⟩

def Complete (u : Scale arc s L P) (z : Plan m) (C : Frame (nominal m p))
    (S : ClockSeed m p) (F Q : Global.Diff → ℝ) : Prop :=
  ∀ (w : StripMark.Solution m p C), StripMark.Covers m p C w →
  ∀ c : Verified m p C, ∀ᶠ g : Global.Diff in 𝓝 (nominal m p),
    Parameters s (F g) (Q g) z.t z.a → Valid (w.row z F Q g) s u.D →
    ∀ root ∈ (m.member p).regions.O, ∀ vs,
    OrbitList (g : M → M) (m.member p).regions root vs →
    Physical u (F g) (Q g) z.t z.a z.radius (c.recentered.seed (s^4) S.β S.θ S.ratio g)
      (g : M → M) (m.member p).regions root vs (readings C g) (w.row z F Q g)

theorem Complete.rounds {u : Scale arc s L P}
    (hc : Complete u z C S F Q) (hz : Shared z) (v : Values m p C S F Q h) :
    Fold.Rounds m p C S F Q P := by
  intro w hw c
  filter_upwards [start u hz w v,hc w hw c] with g hg he root hr vs hvs
  rw [← hg.2.2]
  exact (he hg.1 hg.2.1 root hr vs hvs).rule hg.2.1 hg.1

#print axioms shared
#print axioms start
#print axioms Complete.rounds
end Closing.Fold.Perturb
