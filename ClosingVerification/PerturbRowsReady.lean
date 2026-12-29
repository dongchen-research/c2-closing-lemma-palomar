module

public import ClosingVerification.PerturbRowsBudget
public import ClosingVerification.PerturbImplicitVisit
public import ClosingVerification.JetTotal

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A single extension and a single pair of saddle problems suffice for all regular visits. -/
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


open StripDomain Metric
variable {c : Verified m u C} {E : Extension m u C} {W r κ τ₀ : ℝ}

def originAt (c : Verified m u C) (g : Global.Diff) :=
  Center.axis (c.recentered.shift g)

structure Ready (E : Extension m u C) (g : Global.Diff) (S : ClockSeed m u)
    (F Q : Global.Diff → ℝ) (c : Verified m u C)
    (γ A B T U N ω η W r : ℝ) (ε : ℝ≥0) : Prop where
  rates : Prepared S g (F g) (Q g) γ A B U N ω η ε
  passage : Nonempty (Boundary m u C S g γ A B T ε)
  origin : ‖originAt c g‖ ≤ 1
  both : ‖(originAt c g,E.aux g (originAt c g,0))‖ ≤ 1+‖auxBase‖
  full : ∀ y ∈ closedBall (0:InSpace) (1+W), NormJet (E.full g-E.full (nominal m u)) y r
  aux : ∀ y ∈ closedBall (0:InSpace) (1+W), NormJet (E.aux g-E.aux (nominal m u)) y r
  atLevel : ∀ i, IdentityAt E g (originAt c g) ((-S.β g)^(i+1))
    (S.θ g) (S.ratio g) (i+1) (level c S g i)

theorem origins (E : Extension m u C) (c : Verified m u C) :
    ∀ᶠ g in 𝓝 (nominal m u), ‖originAt c g‖ ≤ 1 ∧
      ‖(originAt c g,E.aux g (originAt c g,0))‖ ≤ 1+‖auxBase‖ := by
  let f := nominal m u
  have hc : ContinuousAt (originAt c) f :=
    Center.axis.continuous.continuousAt.comp c.recentered.cont.1
  have he : originAt c f = 0 := by
    unfold originAt f
    rw [c.recentered.at_zero.1,map_zero]
  have ht : ContinuousAt (fun g : Global.Diff => (g,originAt c g,(0:Angular.Y))) f :=
    continuousAt_id.prodMk (hc.prodMk continuousAt_const)
  have ha : ContinuousAt (fun g => E.aux g (originAt c g,0)) f :=
    (E.aux_regular (originAt c f,0)).value.comp
      (x := f) (f := fun g => (g,originAt c g,(0:Angular.Y))) ht
  have h₀ : E.aux f (originAt c f,0) = auxBase := by
    rw [he,E.aux_reference]
    change auxBase + auxMap (s^4) 0 = auxBase
    rw [map_zero,add_zero]
  have h₁ := hc.norm.eventually (ge_mem_nhds (by simp [he] : ‖originAt c f‖ < 1))
  have h₂ := ha.norm.eventually
    (ge_mem_nhds (by simp [h₀] : ‖E.aux f (originAt c f,0)‖ < 1+‖auxBase‖))
  filter_upwards [h₁,h₂] with g hg hh
  exact ⟨hg,max_le (hg.trans (le_add_of_nonneg_right (norm_nonneg _))) hh⟩

theorem ready (v : Values m u C S F Q t) (c : Verified m u C)
    (h : Strict b (b/s^4) (2*l) (2*σ) (12*s^4) (s^4/512) U N ω)
    (hη : 0 < η) (hr : 0 < r) (W : ℝ) :
    ∃ E : Extension m u C, ∀ᶠ g in 𝓝 (nominal m u), Captures E g ∧
      ∃ (γ A B T : ℝ) (ε : ℝ≥0), Ready E g S F Q c γ A B T U N ω η W r ε := by
  obtain ⟨E,w,hs,_,he⟩ := capture_seed c S v.hp
  have hk := isCompact_closedBall (0:InSpace) (1+W)
  refine ⟨E,?_⟩
  filter_upwards [prepared v h hη,origins E c,he,
    small_difference E.full_regular hr hk,small_difference E.aux_regular hr hk]
    with g hg ho hc hf ha
  obtain ⟨γ,A,B,T,ε,hpass,hprep⟩ := hg
  refine ⟨hc.2.1,γ,A,B,T,ε,hprep,hpass,ho.1,ho.2,hf,ha,?_⟩
  unfold originAt
  rw [← hs]
  exact hc.2.2

theorem supply_of_ready (hb : 0 < b) (hb' : b ≤ 1/100000)
    (hs : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ W ξ : ℝ, 1 ≤ W → 0 < ξ →
      ∃ N U ω r : ℝ, 1 ≤ N ∧ 1 ≤ U ∧ 0 < ω ∧ 0 < r ∧
      ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ → κ ≤ 12*s^4 →
      ∀ (σ l : ℝ), l ∈ Ioo 0 σ →
      ∀ (m : Family d b R s σ l δ K) (u : Rect s) (C : Frame (nominal m u))
        (S : ClockSeed m u) (F Q : Global.Diff → ℝ) (z : Plan m),
        z.κ = κ → z.v = κ/4 → z.t = s^4/512 → z.a = 12*s^4 →
        ∀ c : Verified m u C, ∀ E : Extension m u C, ∀ g, ∀ γ A B T ε,
          Ready E g S F Q c γ A B T U N ω r W r ε → Supplied E g S F Q c z W ξ) :
    Supply d b R δ K := by
  filter_upwards [hs,small_strict hb hb',self_mem_nhdsWithin] with s hsc hsm hsp W ξ hW hξ
  obtain ⟨N,U,ω,r,hN,hU,hω,hr,hκ⟩ := hsc W ξ hW hξ
  have h₁ : 0 < s := hsp
  have h₂ : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ ≤ 12*s^4 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by positivity : 0 < 12*s^4))
  filter_upwards [hκ,h₂,self_mem_nhdsWithin] with κ hh hl hp
  filter_upwards [hsm N U ω hN hU hω,self_mem_nhdsWithin] with σ hσ hσ'
  obtain ⟨l,h₃⟩ := exists_between (show 0 < σ from hσ')
  refine ⟨l,h₃,?_⟩
  intro m u C S F Q t _ v z _ hk hv ht ha c
  obtain ⟨E,he⟩ := ready v c (hσ l h₃) hr hr W
  refine ⟨E,?_⟩
  filter_upwards [he] with g hg
  obtain ⟨hc,γ,A,B,T,ε,hready⟩ := hg
  exact ⟨hc,hh hp hl σ l h₃ m u C S F Q z hk hv ht ha c E g γ A B T ε hready⟩

#print axioms ready
#print axioms supply_of_ready
end Closing.Fold.Perturb
