module

public import ClosingVerification.FamilyChart

@[expose] public section
/-! Use one perturbation bound in the original coordinates for every
splitting. The nonlinear error may have a nonzero derivative at zero. -/
noncomputable section
namespace Closing.Saddle
open Filter Topology ContinuousLinearMap
open scoped NNReal
set_option maxHeartbeats 1100000

variable {P E F S U : Type} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]

structure ErrorBound (f : E → F) (ε : ℝ≥0) : Prop where
  smooth : ContDiff ℝ 2 f
  zero : f 0 = 0
  first : ∀ x, ‖fderiv ℝ f x‖ ≤ ε
  second : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ε

theorem ErrorBound.pre {f : E → F} {ε : ℝ≥0} (h : ErrorBound f ε)
    (A : S →L[ℝ] E) (hA : ‖A‖ ≤ 1) : ErrorBound (f ∘ A) ε := by
  refine ⟨h.smooth.comp A.contDiff,by simp [h.zero],?_,Gap.pre_bound A hA h.smooth h.zero h.first h.second⟩
  intro x
  rw [fderiv_comp x (h.smooth.differentiable (by decide) _) A.differentiableAt,A.fderiv]
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hA |>.trans (h.first _))

theorem ErrorBound.post {f : E → F} {ε : ℝ≥0} (h : ErrorBound f ε)
    (A : F →L[ℝ] S) (hA : ‖A‖ ≤ 1) : ErrorBound (A ∘ f) ε := by
  have hz : ‖A‖ ≤ ((1:ℝ≥0) : ℝ) := hA
  refine ⟨A.contDiff.comp h.smooth,by simp [h.zero],?_,?_⟩
  · intro x
    have hd := size_linear .first x h.smooth A hz
    rw [NNReal.coe_one,one_mul] at hd
    exact hd.trans (h.first _)
  · intro x
    have hd := size_linear .second x h.smooth A hz
    rw [NNReal.coe_one,one_mul] at hd
    exact hd.trans (h.second _)

def Deviates (p : P) (f : P → E → E) (T : E → E) : Prop :=
  ∃ ε : P → ℝ≥0, Tendsto (fun q => (ε q : ℝ)) (𝓝 p) (𝓝 0) ∧ ε p = 0 ∧
    ∀ᶠ q in 𝓝 p, ErrorBound (fun x => f q x - T x) (ε q)

variable {p : P} {f : P → E × F → E × F} {T : E × F → E × F}

theorem Deviates.split (h : Deviates p f T)
    (m : E × F → S × U) (L : E × F →L[ℝ] S × U) (R : S × U →L[ℝ] E × F)
    (hm : ⇑L = m) (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1) (hi : ∀ x, R (m x) = x)
    {A : S →L[ℝ] S} {B : U ≃L[ℝ] U}
    (hn : ∀ x, L (T x) = (A (m x).1,B (m x).2))
    {s : ℝ} (ha : ‖A‖ < s) (hb : ‖(B.symm : U →L[ℝ] U)‖ * max s (s^2) < 1) :
    GraphGrowth.FamilyBounds p m s f := by
  obtain ⟨ε,he,h₀,hu⟩ := h
  let D := fun q => L ∘ ((fun x => f q x - T x) ∘ R)
  let u := fun q => (fst ℝ S U) ∘ D q
  let v := fun q => (snd ℝ S U) ∘ D q
  refine ⟨‖A‖₊,‖(B.symm : U →L[ℝ] U)‖₊,ε,fun q => step A B (u q) (v q),ha,hb,he,h₀,?_⟩
  filter_upwards [hu] with q hq
  have hd : ErrorBound (D q) (ε q) := (hq.pre R hR).post L hL
  have hp : ErrorBound (u q) (ε q) := hd.post _ (norm_fst_le _ _ _)
  have hr : ErrorBound (v q) (ε q) := hd.post _ (norm_snd_le _ _ _)
  refine ⟨?_,⟨A,B,u q,v q,rfl,le_rfl,le_rfl,hp.smooth,hr.smooth,hp.zero,hr.zero,
    hp.first,hr.first,hp.second,hr.second⟩⟩
  intro x
  change m (f q x) = (A (m x).1, B (m x).2) + D q (m x)
  rw [← hn]
  simp only [D,Function.comp_apply,hi,map_sub,add_sub_cancel]
  rw [hm]

#print axioms Deviates.split
end Closing.Saddle

