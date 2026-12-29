module

public import ClosingVerification.SaddleCoordinates
public import ClosingVerification.FixedCenter
public import ClosingVerification.LinkHessian

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Uniform errors after a fixed linear identification. This permits
Euclidean plane norms and a pullback of the inverse arrow. -/
noncomputable section
namespace Closing.Saddle
open Filter Topology ContinuousLinearMap
open scoped NNReal
set_option maxHeartbeats 1050000

variable {P Q E F G : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {p : P} {q : Q}

def cost (A : E →L[ℝ] F) := (1:ℝ≥0) + ‖A‖₊ + ‖A‖₊^2

theorem Errors.pre {g : E → F} {ε : ℝ≥0} (h : Errors g ε) (A : G →L[ℝ] E) :
    Errors (g ∘ A) (ε * cost A) := by
  have h₁ : 1 ≤ (cost A : ℝ) := by unfold cost; push_cast; nlinarith [norm_nonneg A]
  have h₂ : ‖A‖ ≤ (cost A : ℝ) := by unfold cost; push_cast; nlinarith
  have h₃ : ‖A‖^2 ≤ (cost A : ℝ) := by unfold cost; push_cast; linarith [norm_nonneg A]
  refine ⟨h.smooth.comp A.contDiff,?_,?_,?_⟩
  · intro x
    exact (h.value (A x)).trans (le_mul_of_one_le_right ε.coe_nonneg h₁)
  · intro x
    rw [fderiv_comp x (h.smooth.differentiable (by decide) _) A.differentiableAt,A.fderiv]
    exact (opNorm_comp_le _ _).trans (mul_le_mul (h.first _) h₂ (norm_nonneg _) ε.coe_nonneg)
  · intro x
    have hs := LinkRound.second_linear A x
    have ht := LinkRound.norm_second_comp (f := g) (g := A) (x := x)
      h.smooth.contDiffAt A.contDiff.contDiffAt
    rw [hs,@norm_zero (G →L[ℝ] G →L[ℝ] E) _,mul_zero,zero_add,A.fderiv] at ht
    exact ht.trans (mul_le_mul (h.second _) h₃ (sq_nonneg _) ε.coe_nonneg)

theorem Errors.post {g : E → F} {ε : ℝ≥0} (h : Errors g ε) (A : F →L[ℝ] G) :
    Errors (A ∘ g) (‖A‖₊ * ε) := by
  refine ⟨A.contDiff.comp h.smooth,?_,?_,?_⟩
  · intro x
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.value x) (norm_nonneg _))
  · intro x
    exact (size_linear .first x h.smooth A (a := ‖A‖₊) le_rfl).trans
      (mul_le_mul_of_nonneg_left (h.first x) (norm_nonneg _))
  · intro x
    exact (size_linear .second x h.smooth A (a := ‖A‖₊) le_rfl).trans
      (mul_le_mul_of_nonneg_left (h.second x) (norm_nonneg _))

def Vanishes (p : P) (u : P → E → F) : Prop :=
  RegularAt p u ∧ u p = 0 ∧ ∃ ε : P → ℝ≥0,
    Tendsto (fun q => (ε q : ℝ)) (𝓝 p) (𝓝 0) ∧ ε p = 0 ∧
    ∀ᶠ q in 𝓝 p, Errors (u q) (ε q)

namespace Vanishes
variable {u : P → E → F}

theorem pre (h : Vanishes p u) (A : G →L[ℝ] E) :
    Vanishes p (fun q => u q ∘ A) := by
  obtain ⟨hr,h₀,ε,he,hz,hu⟩ := h
  refine ⟨hr.pre A.contDiff,by change u p ∘ A = 0; rw [h₀]; rfl,fun q => ε q * cost A,?_,by simp [hz],
    hu.mono fun _ hq => hq.pre A⟩
  simpa only [NNReal.coe_mul,zero_mul] using he.mul_const (cost A : ℝ)

theorem post (h : Vanishes p u) (A : F →L[ℝ] G) :
    Vanishes p (fun q => A ∘ u q) := by
  obtain ⟨hr,h₀,ε,he,hz,hu⟩ := h
  refine ⟨hr.post A.contDiff,by ext x; simp [h₀],fun q => ‖A‖₊ * ε q,?_,by simp [hz],
    hu.mono fun _ hq => hq.post A⟩
  simpa only [NNReal.coe_mul,mul_zero] using he.const_mul (‖A‖₊ : ℝ)

theorem along (h : Vanishes p u) {j : Q → P} (hc : ContinuousAt j q) (he : j q = p) :
    Vanishes q (fun z => u (j z)) := by
  subst p
  obtain ⟨hr,h₀,ε,ht,hz,hu⟩ := h
  exact ⟨hr.along hc rfl,h₀,ε ∘ j,ht.comp hc,hz,hc.eventually hu⟩

end Vanishes
#print axioms Vanishes.pre
#print axioms Vanishes.post
#print axioms Vanishes.along
end Closing.Saddle
