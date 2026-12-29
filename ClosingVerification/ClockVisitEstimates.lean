module

public import ClosingVerification.Calibrated
public import ClosingVerification.StripAssembly

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Common clocks for all periodic trajectories and levels. -/
noncomputable section
namespace Closing.StripPeriodic
open Filter Topology Set Filtration Carry StripGate StripOrbit Global Local Local.Split
open Mixed Angular StripDomain
set_option maxHeartbeats 1850000
variable {Δ b R s σ l δ t ε H D τ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s)

def PreparedVisits (C : Frame (nominal a p)) (z : Fold.ClockSeed a p)
    (P Q : Global.Diff → ℝ) : Prop :=
  ∃ (w : Windows (form a p) R) (γ A B : Global.Diff → ℝ) (H ε : ℝ),
    γ (nominal a p) = b ∧ A (nominal a p) = b/s^4 ∧ B (nominal a p) = b/s^4 ∧
    ContinuousAt γ (nominal a p) ∧ ContinuousAt A (nominal a p) ∧ ContinuousAt B (nominal a p) ∧
    (∀ g, z.ratio g = γ g / z.β g ∧ P g = z.β g / A g ∧ Q g = z.β g / B g) ∧
    Boxes (nominal a p) a.r w.L ((form a p).step 3 '' w.U) C z.β γ z.θ A B ∧
    Entrances a p C H ε ∧
    ∀ᶠ g : Global.Diff in 𝓝 (nominal a p), ∀ root ∈ (a.member p).regions.O, ∀ vs,
      OrbitList (g : M → M) (a.member p).regions root vs →
      Arrows C g (a.member p).regions root w.L ((form a p).step 3 '' w.U) R

structure Values (C : Frame (nominal a p)) (z : Fold.ClockSeed a p)
    (P Q : Global.Diff → ℝ) (t : ℝ) : Prop where
  hp : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g))
  hq : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.Q g).symm)
  np : P (nominal a p) = s^4
  nq : Q (nominal a p) = s^4
  cp : ContinuousAt P (nominal a p)
  cq : ContinuousAt Q (nominal a p)
  prepared : PreparedVisits a p C z P Q
  estimates : ∀ c : Verified a p C, ∀ᶠ g : Global.Diff in 𝓝 (nominal a p),
    ∀ root ∈ (a.member p).regions.O, ∀ vs,
    OrbitList (g : M → M) (a.member p).regions root vs →
    ∀ i, Switch.magnitude s i (c.recentered.seed (s^4) z.β z.θ z.ratio g) ≤ 1 →
    ∀ x v, Retained (g : M → M) (a.member p).regions i root x v →
      StripOrbit.Estimates d (g : M → M) (readings C g) t (s^4) (P g) (Q g) (i+1) x v

variable {C : Frame (nominal a p)} {β γ θ A B : Global.Diff → ℝ}

theorem values_of_clocks
    {w : Windows (form a p) R} {L U : Set Model}
    (h : Calibrated (nominal a p) a.r L U C β γ θ A B H D ε)
    (iL : w.L ⊆ L) (iU : (form a p).step 3 '' w.U ⊆ U)
    (ha : ∀ᶠ g : Global.Diff in 𝓝 (nominal a p), ∀ root ∈ (a.member p).regions.O, ∀ vs,
      OrbitList (g : M → M) (a.member p).regions root vs →
      Arrows C g (a.member p).regions root w.L ((form a p).step 3 '' w.U) R)
    (he : Entrances a p C H (ε/2)) (ht : StepTest a p C t D ε)
    (hb : b < 1/100) (hs : s^4*(D+ε) < 1/128) :
    ∃ z P Q, Values a p C z P Q t := by
  let f := nominal a p
  have hb₀ : 0 < b := a.rate ▸ a.r.hb
  have hsp := a.scale.pos
  obtain ⟨b₀,g₀,t₀,a₀,b₁⟩ := h.base
  obtain ⟨bc,gc,tc,ac,bc'⟩ := h.cont
  let ρ : Global.Diff → ℝ := fun g => γ g / β g
  let P : Global.Diff → ℝ := fun g => β g / A g
  let Q : Global.Diff → ℝ := fun g => β g / B g
  have hρ : ρ f = 1 := by unfold ρ f; rw [b₀,g₀,div_self a.r.hb.ne']
  have hp : P f = s^4 := by unfold P f; rw [b₀,a₀,a.rate,a.expansion]; field_simp
  have hq : Q f = s^4 := by unfold Q f; rw [b₀,b₁,a.rate,a.expansion]; field_simp
  have cρ : ContinuousAt ρ f := gc.div bc (by rw [b₀]; exact a.r.hb.ne')
  have cp : ContinuousAt P f := bc.div ac (by rw [a₀]; exact a.r.ha.ne')
  have cq : ContinuousAt Q f := bc.div bc' (by rw [b₁]; exact a.r.ha.ne')
  let z : Fold.ClockSeed a p := ⟨β,θ,ρ,⟨b₀.trans a.rate,t₀,hρ⟩,bc,tc,cρ⟩
  have h1 : 1 < a.r.a := by
    rw [a.expansion,lt_div_iff₀ (by positivity : 0 < s^4)]
    linarith [a.scale.exp]
  have h2 : ∀ᶠ g : Global.Diff in 𝓝 f, |ρ g - 1| ≤ s^9 := by
    have hn : |ρ f - 1| < s^9 := by rw [hρ,sub_self,abs_zero]; positivity
    exact ((cρ.sub continuousAt_const).abs.eventually (gt_mem_nhds hn)).mono fun _ hg => hg.le
  have ht₁ : ∀ᶠ g in 𝓝 f, P g * (D+ε) < 1/128 :=
    (cp.mul_const _).eventually (gt_mem_nhds (by change P f * (D+ε) < _; rw [hp]; exact hs))
  have ht₂ : ∀ᶠ g in 𝓝 f, Q g * (D+ε) < 1/128 :=
    (cq.mul_const _).eventually (gt_mem_nhds (by change Q f * (D+ε) < _; rw [hq]; exact hs))
  refine ⟨z,P,Q,h.hp,h.hq,hp,hq,cp,cq,?_,?_⟩
  · refine ⟨w,γ,A,B,H,ε/2,g₀.trans a.rate,a₀.trans a.expansion,b₁.trans a.expansion,
      gc,ac,bc',fun _ => ⟨rfl,rfl,rfl⟩,?_,he,ha⟩
    intro T η hT hη hg
    filter_upwards [h.boxes T η hT hη hg] with g hb
    obtain ⟨P',Q',hagg,hp',hq'⟩ := hb
    exact ⟨P',Q',⟨fun x hx => hagg.p x (iL hx),fun x hx => hagg.q x (iU hx)⟩,hp',hq'⟩
  intro c
  filter_upwards [ht c.toSolution β θ ρ,h.steps,ha,he,h2,ht₁,ht₂,
    bc.eventually (lt_mem_nhds (show b/2 < β (nominal a p) by rw [b₀,a.rate]; linarith)),
    bc.eventually (gt_mem_nhds (show β (nominal a p) < 1/16 by rw [b₀,a.rate]; linarith)),
    gc.eventually (lt_mem_nhds (show 0 < γ (nominal a p) by rw [g₀,a.rate]; exact hb₀)),
    gc.eventually (gt_mem_nhds (show γ (nominal a p) < 1/16 by rw [g₀,a.rate]; linarith)),
    ac.eventually (lt_mem_nhds (show 1 < A (nominal a p) by rw [a₀]; exact h1)),
    bc'.eventually (lt_mem_nhds (show 1 < B (nominal a p) by rw [b₁]; exact h1))]
    with g hg hcal har hen hratio hP hQ hβ hβ' hγ hγ' hA hB root hx vs ho i hi y v hv
  have hgood : c.toSolution.good β θ ρ g i 0 :=
    (Switch.mass_eq s (c.recentered.seed (s^4) β θ ρ g) (fun _ => 0) i).trans_le hi
  apply hg hβ.le hβ'.le hratio (γ g) (A g) (B g) hγ hγ'.le rfl hA.le hB.le root hx vs ho i hgood y v hv
  obtain ⟨P',Q',hagg,htp,htq⟩ := hcal.2
  obtain ⟨hu,hv',_⟩ := stays (har root hx vs ho) hv
  exact full_steps (hen root hx vs ho i y v hv) hagg
    (fun j hj => ⟨iL (hu j hj).1,(hu j hj).2⟩)
    (fun j hj => ⟨iU (hv' j hj).1,(hv' j hj).2⟩)
    htp htq hP.le hQ.le

#print axioms values_of_clocks
end Closing.StripPeriodic
