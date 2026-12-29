module

public import ClosingVerification.PerturbImplicitCapture
public import ClosingVerification.PerturbRowsWide

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Integrate the uniform regular solves with the actual low visits,
then pass to the one-cell hypothesis used by the round induction. -/
noncomputable section
namespace Closing.Fold.Perturb
open Filter Set Topology Function
open LinkRound Nominal Nominal.RoundBox Nominal.Rows Global Local Mixed Filtration StripPeriodic
open StripOrbit Carry StripObserved StripDomain Angular Local.Split
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 140000
variable {Δ b R s σ l δ L P t a h p q τ W ε H T U V B C₀ τ₀ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {arc : Nominal.Arcs d} {u₀ : Rect s}
  {C : Frame (nominal m u₀)} {S : ClockSeed m u₀} {F Q : Global.Diff → ℝ}
  {g : Global.Diff} {root : M} {D : Regions M} {i : ℕ} {X : State} {z : Plan m}
  {e : Extension m u₀ C} {c : Verified m u₀ C} {j : Fin 3} {k : Fin 4}
  {x y : Node M} {vs : List Visit}

structure Available (arc : Nominal.Arcs d) (s H T C₀ τ₀ τ t W ε : ℝ) : Prop where
  pos : 0 < s
  one : s ≤ 1
  tiny : s^4 ≤ 1/1024
  wide : 1 ≤ H
  cost : 1 ≤ T
  interval : H*s ≤ 1/32
  guide : Aligned arc s H T t
  solve : ∀ (r : StripStep.Entry) (E J : Perturb.Arcs)
      (P : DataPoint → DataPoint) (D : DataPoint → Ends),
    Window.mass r ≤ 1 →
    (∀ j e, PerturbArc.Normal (arc j e) s (Window.U r) (Window.W r) C₀ τ₀
      (System.angles (Window.z r)) (Window.jet r) (E j e) (J j e)) →
    PerturbImplicit.inBox d (System.angles (Window.z r)) (Window.jet r) s
      (Window.U r) (Window.W r) W ε (auxMap (s^4)) P D →
    let f := PerturbArc.family arc s (Window.U r) (Window.W r) E J
    ∀ j e, ∃ G,
      PerturbImplicit.BranchResult (arc j e) (System.angles (Window.z r))
        s (Window.U r) T t τ (error s) (auxMap (s^4)) P D f G

theorem eventual_available (arc : Nominal.Arcs d) (hC : 1 ≤ C₀) (ht : 0 < τ₀)
    (hH : 1 ≤ H) (hT : 1 ≤ T) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ t W ε : ℝ, 1 ≤ W ∧ 0 < ε ∧
      Available arc s H T C₀ τ₀ τ t W ε := by
  obtain ⟨A,hA,haux⟩ := auxMap_bound
  obtain ⟨t,τ',W,ht',hτ',_,_,hu⟩ := PerturbImplicit.uniform_arcs Aux arc hC ht
    (zero_le_one.trans hA) (zero_le_one.trans hT)
  have he : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ≤ τ' :=
    (eventually_le_nhds hτ').filter_mono nhdsWithin_le_nhds
  filter_upwards [he] with τ hτ
  have tiny {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (h : f 0 < b) :
      ∀ᶠ s : ℝ in 𝓝[>] 0, f s ≤ b :=
    ((hf.tendsto 0).eventually (eventually_le_nhds h)).filter_mono nhdsWithin_le_nhds
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have h₁ : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 := tiny (f := id) continuous_id zero_lt_one
  have h₂ : ∀ᶠ s : ℝ in 𝓝[>] 0, s^4 ≤ 1/1024 := tiny (by fun_prop) (by norm_num)
  have h₃ : ∀ᶠ s : ℝ in 𝓝[>] 0, H*s ≤ 1/32 := tiny (by fun_prop) (by norm_num)
  filter_upwards [hs,h₁,h₂,h₃,eventual_aligned arc ht' H T,hu] with s hs h₁ h₂ h₃ ha h
  obtain ⟨ε,hε,hg⟩ := h (error s) (by unfold error; positivity)
  refine ⟨t,max 1 W,ε,le_max_left _ _,hε,hs,h₁,h₂,hH,hT,h₃,ha,?_⟩
  intro r E J P D hr hn hb f j k
  have hj : ‖Window.jet r‖ ≤ 1 := by
    have hv := StripStep.head_good hr
    rw [Prod.norm_def] at hv
    exact (max_le_iff.mp hv).1
  have hw := (max_le_iff.mp hr).2
  have hv : |Window.U r| ≤ 1 := by linarith [abs_nonneg (Window.W r)]
  have hq := haux (s^4) ⟨by positivity,by linarith⟩
  obtain ⟨G,hG⟩ := hg _ _ _ _ E J _ P D hj hv hn hq
    (hb.weaken (le_max_right 1 W) le_rfl)
  exact ⟨G j k,(hG j k).restrict le_rfl hτ⟩

theorem Available.visits (h : Available arc s H T C₀ τ₀ τ t W ε)
    (hp : PackedVisits e g S F Q c T) (hs : Supplied e g S F Q c z W ε)
    (hr : root ∈ (m.member u₀).regions.O)
    (ho : OrbitList (g : M → M) (m.member u₀).regions root vs) :
    WideIndividual arc L H C₀ τ₀ τ C g (m.member u₀).regions root z (F g) (Q g)
      (c.recentered.seed (s^4) S.β S.θ S.ratio g) := by
  intro i hi r X hL hR j k E J hN f
  obtain ⟨n,hn⟩ := hs i hi X hL hR j
  have hm : Window.mass r ≤ 1 :=
    (Switch.mass_eq s (c.recentered.seed (s^4) S.β S.θ S.ratio g) (fun _ => 0) i).trans_le hi
  obtain ⟨G,hg⟩ := h.solve r E J n.equations n.output hm hN hn.close j k
  refine ⟨n.output ∘ G,hg.estimate,?_⟩
  intro x w hw hx
  obtain ⟨u,he,ht,hl⟩ := hn.located hr ho hx h.pos h.one h.tiny h.wide h.cost h.interval h.guide hi hp
  have ha : (w,u) = G w := hg.actual (w,u) hw hl he
  exact (congrArg n.output ha.symm).trans ht

theorem Supply.wide (h : Supply d b R δ K)
    (hb : 0 < b) (hb' : b < 1/100) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1/1024) :
    WideSingleVisits d b R δ K := by
  obtain ⟨T,hT,hp⟩ := uniform_packed d hb hb' hΔ hΔ' R δ K
  intro L _
  refine ⟨canonicalArcs d,?_⟩
  intro H C₀ τ₀ hH hC ht
  filter_upwards [eventual_available (canonicalArcs d) hC ht hH hT] with τ hτ
  filter_upwards [hτ,hp,h] with s ha hp hs
  obtain ⟨t,W,ε,hW,hε,hw⟩ := ha
  filter_upwards [hs W ε hW hε] with κ hκ
  filter_upwards [hp,hκ] with σ hp hσ
  obtain ⟨l,hl,hall⟩ := hσ
  refine ⟨l,hl,?_⟩
  intro m u C S F Q t ht hv z hz hk hkv ht' ha _ c
  obtain ⟨e,he⟩ := hall m u C S F Q t ht hv z hz hk hkv ht' ha c
  filter_upwards [he,hp l hl m u C S F Q t hv c e] with g hg hpg root hr vs ho
  exact hw.visits (hpg hg.1) hg.2 hr ho

#print axioms eventual_available
#print axioms Available.visits
#print axioms Supply.wide
end Closing.Fold.Perturb
