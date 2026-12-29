module

public import ClosingVerification.JetLoss
public import ClosingVerification.JetBox
public import ClosingVerification.JetRegular
public import ClosingVerification.PerturbImplicitRead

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

namespace NormJet
open LinkRound
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {u v w : E → F} {ε : ℝ}

theorem error (h : NormJet w x ε) (he : ∀ y, u y - v y = w y)
    (hv : ContDiffAt ℝ 2 v x) : Error u v x ε := by
  have hw : u - v = w := funext he
  subst w
  have hu : ContDiffAt ℝ 2 u x := by simpa only [Pi.sub_apply,sub_add_cancel] using h.smooth.add hv
  refine ⟨hu,h.value,?_,?_⟩
  · rw [←fderiv_sub (hu.differentiableAt (by decide)) (hv.differentiableAt (by decide))]
    exact h.first
  · rw [←second_sub hu hv]; exact h.second

theorem linear (A : E →L[ℝ] F) (ha : ‖A‖ ≤ 1) (hR : 1 ≤ ε) (hx : ‖x‖ ≤ ε) :
    NormJet A x ε := by
  refine ⟨A.contDiff.contDiffAt,?_,by rw [A.fderiv];exact ha.trans hR,?_⟩
  · exact (A.le_of_opNorm_le ha x).trans (by simpa)
  · rw [second_linear,normZero₂ E F]; exact zero_le_one.trans hR
end NormJet

def cost (R : ℝ) := R * R * (1+R+R^2) + R + 2
def margin (R : ℝ) := (1+‖PerturbImplicit.pack‖) * cost R

theorem positive_cost {R : ℝ} (hR : 1 ≤ R) : 2 ≤ cost R := by
  have h := zero_le_one.trans hR
  exact le_add_of_nonneg_left (by positivity)

theorem positive_margin {R : ℝ} (hR : 1 ≤ R) : cost R ≤ margin R :=
  le_mul_of_one_le_left ((by norm_num : (0:ℝ) ≤ 2).trans (positive_cost hR)) (by simp)

variable {M ε : ℝ} {x : DataPoint}
def OnBox (u : InSpace → Angular.Y) (M ε : ℝ) :=
  ∀ y ∈ closedBall (0:InSpace) (1+M), NormJet u y ε

theorem dilated_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : InSpace → F} {a : InSpace} {t : ℝ} {w : DataPoint → InSpace}
    (hM : 1 ≤ M) (hε : 0 ≤ ε) (ha : ‖a‖ ≤ 1) (ht : |t| ≤ 1) (hn : t ≠ 0)
    (hu : ∀ y ∈ closedBall (0:InSpace) (1+M), NormJet u y ε)
    (hw : NormJet w x M) :
    NormJet (blow u a t ∘ w) x (ε * (M*M*(1+M+M^2))) ∧ ‖fderiv ℝ u a‖ ≤ ε ∧
    ContDiffAt ℝ 2 u a := by
  have h₁ := hu a (by rw [mem_closedBall,dist_zero_right];linarith)
  have hs (z : InSpace) (hz : ‖z‖ ≤ M) := hu (a+t • z) (by
    rw [mem_closedBall,dist_zero_right]
    refine (norm_add_le _ _).trans (add_le_add ha ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hz)
  refine ⟨?_,h₁.first,h₁.smooth⟩
  have hj := jet_blow hM hε hn (f := u) (a := a) (fun z hz =>
    ⟨(hs z hz).smooth,(hs z hz).second⟩) hw.value
  exact (hj.comp hw).mono (le_of_eq (by ring))

namespace Functions

theorem bounds (hi : IdentityAt e g m.o m.h θ ρ k j)
    (hM : 1 ≤ M) (hε : ε ≤ 1) (hx : ‖x‖ ≤ M) (ho : ‖m.o‖ ≤ 1) (ht : |m.h| ≤ 1)
    (hf : ∀ y ∈ closedBall (0:InSpace) (1+M), NormJet (e.full g-e.full (nominal a p)) y ε)
    (ha : ∀ y ∈ closedBall (0:InSpace) (1+M), NormJet (e.aux g-e.aux (nominal a p)) y ε)
    (hp : NormJet m.pTail x ε) (hq : NormJet m.qTail x ε) :
    NormJet (m.quadLoss (Window.jet j)) x (ε * cost M) ∧
    NormJet m.gluLoss x (ε * cost M) := by
  have h₀ := hp.nonneg
  have h₁ : 0 ≤ M := zero_le_one.trans hM
  have ha' : ‖(m.o,(0:Angular.Y))‖ ≤ 1 := by simpa [Prod.norm_def] using ho
  have hb : NormJet (fun y : DataPoint => y.2.1) x M := by
    apply NormJet.linear (jointPoint (E := Arguments) (F := Aux)) _ hM hx
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hw : NormJet m.lifted x M := hb.pair ((hp.scale _).mono
    ((mul_le_of_le_one_left hp.nonneg ht).trans (hε.trans hM)))
  have hz : NormJet m.axisTail x M :=
    (NormJet.zero x h₁).pair (hp.mono (hε.trans hM))
  obtain ⟨hf₁,hf₂,hf₃⟩ := dilated_bound hM h₀ ha' ht hi.nonzero hf hw
  obtain ⟨ha₁,ha₂,_⟩ := dilated_bound hM h₀ ha' ht hi.nonzero ha hw
  have hf' : DifferentiableAt ℝ (e.full g) (m.o,0) := by
    have hn : ContDiffAt ℝ 2 (e.full (nominal a p)) (m.o,0) :=
      (e.full_regular (m.o,0)).smooth.self_of_nhds
    exact Center.first_diff (by simpa only [Pi.sub_apply,sub_add_cancel] using hf₃.add hn)
  constructor
  · have hd := (hz.post _).mono (mul_le_mul_of_nonneg_right hf₂ h₁)
    have he := (((hf₁.add hd).sub hp).sub hq).mono
      (show _ ≤ ε * cost M from le_of_eq (by unfold cost; ring))
    rw [funext (quad_identity hi hf')]
    exact he
  · have hd := (hw.post _).mono (mul_le_mul_of_nonneg_right ha₂ h₁)
    have hg := (ha₁.scale m.h).mono (mul_le_of_le_one_left ha₁.nonneg ht)
    have he := ((NormJet.zero (F := Aux) x (le_refl 0)).sub (hg.add hd)).mono
      (show _ ≤ ε * cost M by unfold cost;linarith only [h₀])
    rw [funext (glu_identity (m := m) hi.nonzero)]
    exact he

#print axioms bounds
end Functions
end Closing.StripDomain
