module

public import ClosingVerification.PerturbRowsNumbers
public import ClosingVerification.PerturbRowsWide

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Common choices of the saddle maps and the rates, uniform in depth.
The requested proximity can be specified after the clock data and
transverse scales have been fixed. -/
noncomputable section
open Filter Set Topology Function
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox Nominal.Rows Global Local Mixed Filtration StripPeriodic
open StripOrbit Carry StripObserved Local.Split
open scoped NNReal
set_option maxHeartbeats 1800000

variable {Δ b R s σ l δ L P t a h p q τ γ A B T U N ω η : ℝ} {K : Set Concrete.V}
  {d : Switch.Data Δ} {m : Family d b R s σ l δ K} {arc : Nominal.Arcs d} {u : Rect s}
  {C : Frame (nominal m u)} {S : ClockSeed m u} {F Q : Global.Diff → ℝ}
  {g : Global.Diff} {root : M} {D : Regions M} {i : ℕ} {X : State} {z : Plan m}
  {e j : Fin 4} {x y : Node M} {vs : List Visit} {ε : ℝ≥0}

structure Prepared (S : ClockSeed m u) (g : Global.Diff) (p q γ A B U N ω η : ℝ)
    (ε : ℝ≥0) : Prop where
  ratio : S.ratio g = γ / S.β g
  entry : p = S.β g / A
  exit : q = S.β g / B
  βnear : |S.β g-b| ≤ η
  γnear : |γ-b| ≤ η
  Anear : |A-b/s^4| ≤ η
  Bnear : |B-b/s^4| ≤ η
  pnear : |p-s^4| ≤ η
  qnear : |q-s^4| ≤ η
  radial : |S.ratio g-1| ≤ η
  slow : b/2 ≤ S.β g
  slow' : S.β g ≤ 2*b
  slowQ : b/2 ≤ γ
  slowQ' : γ ≤ 2*b
  small : 0 < ε
  tiny : (ε:ℝ) ≤ η
  cap : (ε:ℝ) ≤ 1/16
  first : BoxForm.Budget (S.β g) A (2*l) (2*σ) (12*s^4) (s^4/512) U N
    (jetCost U) (jetMass N U) (jetBound N U) ω ε
  second : BoxForm.Budget γ B (2*l) (2*σ) (12*s^4) (s^4/512) U N
    (jetCost U) (jetMass N U) (jetBound N U) ω ε

theorem prepared (v : Values m u C S F Q t)
    (h : Strict b (b/s^4) (2*l) (2*σ) (12*s^4) (s^4/512) U N ω) (hη : 0 < η) :
    ∀ᶠ g in 𝓝 (nominal m u), ∃ (γ A B T : ℝ) (ε : ℝ≥0),
      Nonempty (Boundary m u C S g γ A B T ε) ∧
      Prepared S g (F g) (Q g) γ A B U N ω η ε := by
  obtain ⟨γ,A,B,T,hγ,hA,hB,cγ,cA,cB,he,hb⟩ := v.boundary
  have small : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, (ε:ℝ) ≤ η ∧ (ε:ℝ) ≤ 1/16 := by
    have hc : ContinuousAt (fun ε : ℝ≥0 => (ε:ℝ)) 0 := by fun_prop
    exact ((hc.eventually (ge_mem_nhds (by simpa using hη))).and
      (hc.eventually (ge_mem_nhds (by norm_num)))).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,⟨hη',hc⟩,hbudget⟩ :=
    (pos.and (small.and (h.budgets.filter_mono nhdsWithin_le_nhds))).exists
  have hstep := hb T le_rfl ε hε (by linarith)
  have near {f : Global.Diff → ℝ} {d : ℝ} (cf : ContinuousAt f (nominal m u))
      (hf : f (nominal m u) = d) : ∀ᶠ g in 𝓝 (nominal m u), |f g-d| ≤ η :=
    ((cf.sub continuousAt_const).abs).eventually (ge_mem_nhds (by simpa [hf] using hη))
  have slow {f : Global.Diff → ℝ} (cf : ContinuousAt f (nominal m u))
      (hf : f (nominal m u) = b) : ∀ᶠ g in 𝓝 (nominal m u), b/2 ≤ f g ∧ f g ≤ 2*b :=
    (cf.eventually (le_mem_nhds (by rw [hf];linarith [h.hb]))).and
      (cf.eventually (ge_mem_nhds (by rw [hf];linarith [h.hb])))
  have hp' := (S.varies.1.prodMk cA).tendsto
  have hq' := (cγ.prodMk cB).tendsto
  simp only [S.nominal.1,hA] at hp'
  simp only [hγ,hB] at hq'
  have bp := hp'.eventually hbudget
  have bq := hq'.eventually hbudget
  filter_upwards [hstep,near S.varies.1 S.nominal.1,near cγ hγ,near cA hA,near cB hB,
    near v.cp v.np,near v.cq v.nq,near S.varies.2.2 S.nominal.2.2,
    slow S.varies.1 S.nominal.1,slow cγ hγ,bp,bq]
    with g hg hn hn' ha hb hp' hq' hr hf hf' hfirst hsecond
  obtain ⟨h₀,h₁,h₂⟩ := he g
  exact ⟨γ g,A g,B g,T,ε,hg,h₀,h₁,h₂,hn,hn',ha,hb,hp',hq',hr,hf.1,hf.2,hf'.1,hf'.2,
    hε,hη',hc,hfirst,hsecond⟩

#print axioms prepared
end Closing.Fold.Perturb
