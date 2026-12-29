module

public import ClosingVerification.DataInputs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

noncomputable section
open Filter Set Topology Function Metric
namespace Closing.StripDomain
open Angular Local Local.Escape Mixed Center Global StripPeriodic Local.Split
open Fold Fold.Nominal PerturbImplicit StripObserved
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    {e : Extension a p C} {g : Global.Diff}
    {k : ℕ} {θ ρ : ℝ} {j : StripStep.Entry} {m : Functions e g}

open Fold.Nominal.Rows
variable {β γ B W ω κ : ℝ}

structure SmallRegion (e : Extension a p C) (g : Global.Diff) (o : Angular.V) (W ω : ℝ) : Prop where
  origin : ‖o‖ ≤ 1
  aux : ‖(o,e.aux g (o,0))‖ ≤ 1+‖auxBase‖
  first : ∀ y ∈ closedBall (0:InSpace) (1+W),
    NormJet (e.full g-e.full (nominal a p)) y (4*ω)
  second : ∀ y ∈ closedBall (0:InSpace) (1+W),
    NormJet (e.aux g-e.aux (nominal a p)) y (4*ω)

theorem level_size (hs : 0 < s) (hs' : s ≤ 1/2)
    (hm : Window.mass j ≤ 1) (hi : IdentityAt e g m.o m.h θ (γ/β) k j)
    (hh : m.h = (-β)^k) (hb : 0 < β) (_hg : 0 < γ) :
    |s^5*Window.U j| ≤ 1 ∧ |s^5*Window.W j| ≤ 1 ∧ |(γ/β)^k| ≤ 2 ∧
      |m.h| ≤ 2*γ^k := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
  have h₃ : |(Window.jet j).2.2| ≤ 1 := by
    linarith [norm_nonneg (Window.jet j).1,norm_nonneg (Window.jet j).2.1]
  have hw (x : ℝ) (hx : |x| ≤ 1) : |s^5*x| ≤ 1 := by
    rw [abs_mul,abs_of_pos (pow_pos hs _)]
    exact (mul_le_of_le_one_right (by positivity) hx).trans
      (pow_le_one₀ hs.le (by linarith))
  have hr : |s^9*(Window.jet j).2.2| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos (pow_pos hs _)]
    exact (mul_le_of_le_one_right (by positivity) h₃).trans
      ((pow_le_pow_left₀ hs.le hs' 9).trans (by norm_num))
  rw [abs_le] at hr
  refine ⟨hw _ (by linarith [abs_nonneg (Window.W j)]),hw _ (by linarith [abs_nonneg (Window.U j)]),
    by rw [hi.radial,abs_le];constructor <;> linarith,?_⟩
  have hd : 1/2 ≤ (γ/β)^k := by rw [hi.radial];linarith
  rw [div_pow,le_div_iff₀ (pow_pos hb _)] at hd
  rw [hh,abs_pow,abs_neg,abs_of_pos hb];linarith

theorem level_mass (c : Verified a p C) (z : Fold.ClockSeed a p) (i : ℕ)
    (h : Switch.magnitude s i (c.recentered.seed (s^4) z.β z.θ z.ratio g) ≤ 1) :
    Window.mass (level c z g i) ≤ 1 :=
  (Switch.mass_eq s _ (fun _ => 0) i).le.trans h

theorem radius_fit (z : Plan a) (hv : z.v = κ/4) (ha : z.a = 12*s^4) (hk : κ ≤ 12*s^4)
    (i : ℕ) : |z.radius i| ≤ (12*s^4)^(i+1) := by
  rw [abs_of_pos (z.radius_pos i),Plan.radius,hv,ha,pow_succ' (12*s^4) i]
  have h₀ : 0 ≤ 12*s^4 := by positivity
  have hh : κ / 4 ≤ 12*s^4 := by linarith only [hk,h₀]
  exact mul_le_mul_of_nonneg_right hh (pow_nonneg h₀ _)

#print axioms level_size
#print axioms radius_fit
end Closing.StripDomain
