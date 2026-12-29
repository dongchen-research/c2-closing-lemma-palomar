module

public import ClosingVerification.Short.TailCompact
public import ClosingVerification.RoundExclusion

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Safe scales from the infinite-tail contradiction after choosing the
one-round constants. No quantitative finite angular test is used. -/
noncomputable section
namespace Closing.Window
open DigitsReal Rotation Phase Filter Topology Set
open Carry CarryImprovement
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
variable {M J : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    [FiniteDimensional ℝ M] [FiniteDimensional ℝ J]
variable {F : Variation M J} {b θ Δ ε : ℝ}
set_option maxHeartbeats 600000

theorem tail_tolerance
    (hd : Detect F.A) (hb : 0 < b) (h1 : b < 1) (hθ : Irrational θ) (C B : ℝ) :
    ∃ L, 193 ≤ L ∧ ∀ᶠ p : Rates in 𝓝 (0,b,θ), Safe F L C B p := by
  classical
  by_contra h
  have fail (n : ℕ) : ∃ p : Rates, ∃ f : Tape M J,
      dist p (0,b,θ) < 1 / ((n : ℝ) + 1) ∧
      (∀ i ≤ n+193+2, f i ∈ box B) ∧ Bad F (n+193) C p f := by
    by_contra hf
    refine h ⟨n+193,by omega,?_⟩
    filter_upwards [Metric.ball_mem_nhds (0,b,θ) (by positivity : (0:ℝ) < 1/((n:ℝ)+1))]
      with p hp f hf' hz
    exact hf ⟨p,f,Metric.mem_ball.mp hp,hf',hz⟩
  choose p f hp hbox hbad using fail
  have hr : Tendsto p atTop (𝓝 (0,b,θ)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hp n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  exact no_deep_failure hd hb h1 hθ p f (fun n => n+193) hr
    (tendsto_atTop_mono (fun n => Nat.le_add_right n 193) tendsto_id) hbox hbad

theorem tail_scales
    (hd : Detect F.A) (hb : 0 < b) (h1 : b < 1) (hθ : Irrational θ)
    (hΔ : 0 < Δ) (he : 100*Δ < ε) (hsep : Separated Δ)
    (A B R : ℝ) (hA : 1 ≤ A) (hR : 0 < R) :
    ∃ L, 193 ≤ L ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ u : ℝ × ℝ in 𝓝 (b,θ), Scales F L A B R Δ ε (s,u) := by
  obtain ⟨N,hN,h⟩ := tail_tolerance hd hb h1 hθ (budget A) B
  refine ⟨N,hN,?_⟩
  rw [nhds_prod_eq] at h
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have ht : ∀ᶠ s : ℝ in 𝓝[>] 0, s*(A+B) ≤ 2*Δ :=
    (((continuous_id.mul continuous_const : Continuous (fun s : ℝ => s*(A+B))).tendsto 0).eventually
      (eventually_le_nhds (by simp [hΔ] : (0:ℝ)*(A+B) < 2*Δ))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h.curry.filter_mono nhdsWithin_le_nhds,uniform_rounds hA hR,hpos,hs,ht]
    with s hu hr hp hl hm
  filter_upwards [hu] with u hu'
  exact ⟨hu',hsep,hΔ,he,hA,hp,hl,hm,hr⟩

#print axioms tail_scales
end Closing.Window
