module

public import ClosingVerification.MovingPlanes
public import ClosingVerification.SaddleRates
public import ClosingVerification.StripPeriodic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! All retained visits to the switch use a common choice of coordinates. -/
noncomputable section
namespace Closing.StripPeriodic
open Filter Topology Set Filtration Carry StripGate StripOrbit Global Local Local.Split
open Mixed Angular StripDomain
set_option maxHeartbeats 1700000
variable {Δ b R s σ l δ t ε : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s)

def Test (C : Frame (nominal a p)) (t ε : ℝ) : Prop :=
  ∀ (c : Solution a p C) (β θ ratio : Global.Diff → ℝ), ∀ᶠ g : Global.Diff in 𝓝 (nominal a p),
    b/2 ≤ β g → β g ≤ 1/16 → |ratio g-1| ≤ s^9 →
    ∀ (γ A B : ℝ), 0 < γ → γ ≤ 1/16 → ratio g = γ/β g → 1 ≤ A → 1 ≤ B →
    ∀ root ∈ (a.member p).regions.O, ∀ vs,
    OrbitList (g : M → M) (a.member p).regions root vs →
    ∀ i : ℕ, c.good β θ ratio g i 0 → ∀ x v,
    Retained (g : M → M) (a.member p).regions i root x v →
    AtEnds C g (β g) γ A B ε i x v →
    StripOrbit.Estimates d (g : M → M) (readings C g) t (s^4) (β g/A) (β g/B) (i+1) x v

theorem actual_retained (h : Tuned d b s t ε)
    (hab : Separated a.r) (hl : a.r.lam < σ) (hu : σ ≤ 1)
    (hr : σ ≤ (b/2)^2) (hb : R * σ ≤ s^9/3 * (b/2)^2) :
    ∃ C : Frame (nominal a p), Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g)) ∧
      Saddle.RegularAt (nominal a p) (fun g => ⇑(C.Q g).symm) ∧ Test a p C t ε := by
  obtain ⟨w,hw⟩ := retained_estimates a p h hl hu hr hb
  obtain ⟨C,hP,hQ,hi⟩ := moving_planes (a.member p) a.base w.hp w.hq w.ip w.iq hab
  refine ⟨C,hP,hQ,?_⟩
  intro c β θ ratio
  filter_upwards [hw C c hP hQ β θ ratio,hi] with g hg hinv
  exact hg hinv

theorem all_small (d : Switch.Data Δ) (hb : 0 < b) (hb' : b < 1/100)
    (hs : 0 < s) (h : Tuned d b s t ε) (R δ : ℝ) (K : Set Concrete.V) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ l ∈ Ioo 0 σ, ∀ a : Fold.Family d b R s σ l δ K,
      ∀ p : Fold.Rect s, ∃ C : Frame (nominal a p), Test a p C t ε := by
  filter_upwards [Fold.saddle_rates d hb hb' hs R δ K] with σ hσ l hl a p
  obtain ⟨hs',hl',hu,hr,ht⟩ := hσ l hl a
  obtain ⟨C,_,_,he⟩ := actual_retained a p h hs' hl' hu hr ht
  exact ⟨C,he⟩

#print axioms actual_retained
#print axioms all_small
end Closing.StripPeriodic
