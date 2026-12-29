module

public import ClosingVerification.PerturbImplicitLoss

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Affine terminal output and tolerance selection for the implicit solve. -/
noncomputable section
namespace Closing.PerturbImplicit
open Filter Topology Metric LinkRound
set_option maxHeartbeats 1450000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {x : E} {g f : E → F} {D B : F → G} {N M ε : ℝ}

structure Output (u v : E → G) (x : E) (δ : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 u x
  value : ‖u x-v x‖ ≤ δ
  first : ‖fderiv ℝ u x - fderiv ℝ v x‖ ≤ δ
  second : ‖LinkRound.second u x - LinkRound.second v x‖ ≤ δ

structure Terminal (D B : F → G) (u v : F) (M ε : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 D u
  nominal : ContDiffAt ℝ 2 B v
  value : ‖D u - B v‖ ≤ ε + M*‖u-v‖
  first : ‖fderiv ℝ D u - fderiv ℝ B v‖ ≤ ε
  bound : ‖fderiv ℝ B v‖ ≤ M
  second_size : ‖second D u‖ ≤ ε
  affine : second B v = 0

theorem Loss.output (h : Loss f g x N M ε) (ht : Terminal D B (f x) (g x) M ε)
    (hg : ContDiffAt ℝ 2 g x) (hn : 1 ≤ N) (hm : 1 ≤ M) (he : 0 ≤ ε) :
    Output (D ∘ f) (B ∘ g) x (70*M^3*N^5*ε) := by
  have hN : 0 ≤ N := by linarith
  have hM : 0 ≤ M := by linarith
  have mon (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 5) :
      M^i*N^j*ε ≤ M^3*N^5*ε :=
    mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hm hi) (pow_le_pow_right₀ hn hj)
      (by positivity) (by positivity)) he
  have pos : 0 ≤ M^3*N^5*ε := by positivity
  refine ⟨ht.smooth.comp x h.smooth,?_,?_,?_⟩
  · apply ht.value.trans
    linarith only [pos,mon 0 0 (by decide) (by decide),mon 1 1 (by decide) (by decide),
      mul_le_mul_of_nonneg_left h.value hM]
  · rw [fderiv_comp _ (ht.smooth.differentiableAt (by norm_num)) (h.smooth.differentiableAt (by norm_num)),
      fderiv_comp _ (ht.nominal.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
    let A := fderiv ℝ D (f x)
    let C := fderiv ℝ B (g x)
    let U := fderiv ℝ f x
    let V := fderiv ℝ g x
    have hx : A.comp U - C.comp V = (A-C).comp U + C.comp (U-V) := by
      apply ContinuousLinearMap.ext
      intro y
      change A (U y) - C (V y) = (A (U y) - C (U y)) + C (U y-V y)
      rw [map_sub]
      abel
    change ‖A.comp U - C.comp V‖ ≤ _
    rw [hx]
    apply (norm_add_le _ _).trans
    apply (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)).trans
    apply (add_le_add (mul_le_mul ht.first h.first_size (by positivity) he)
      (mul_le_mul ht.bound h.first (by positivity) hM)).trans
    linarith only [pos,mon 0 1 (by decide) (by decide),mon 2 3 (by decide) (by decide)]
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    rw [sub_apply',sub_apply',second_comp ht.smooth h.smooth,second_comp ht.nominal hg,ht.affine]
    let A := fderiv ℝ D (f x)
    let C := fderiv ℝ B (g x)
    let U := fderiv ℝ f x
    have term {S : F →L[ℝ] G} {H : E →L[ℝ] E →L[ℝ] F} {p q : ℝ}
        (hs : ‖S‖ ≤ p) (hh : ‖H‖ ≤ q) :
        ‖S (H v w)‖ ≤ p*q*‖v‖*‖w‖ := by
      have hp : 0 ≤ p := (norm_nonneg _).trans hs
      apply (S.le_opNorm _).trans
      have hu := ((H v).le_opNorm w).trans (mul_le_mul_of_nonneg_right
        ((H.le_opNorm v).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))) (norm_nonneg _))
      exact (mul_le_mul hs hu (norm_nonneg _) hp).trans_eq (by ring)
    have heq : A (LinkRound.second f x v w) + LinkRound.second D (f x) (U v) (U w) -
        (C (LinkRound.second g x v w) + 0) =
        (A-C) (LinkRound.second f x v w) + C ((LinkRound.second f x - LinkRound.second g x) v w) +
          LinkRound.second D (f x) (U v) (U w) := by
      rw [sub_apply',sub_apply',sub_apply',map_sub]
      abel
    change ‖A (LinkRound.second f x v w) + LinkRound.second D (f x) (U v) (U w) -
        (C (LinkRound.second g x v w) + 0)‖ ≤ _
    rw [heq]
    have hh := (bilinear_bound (LinkRound.second D (f x)) U U v w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul ht.second_size h.first_size (by positivity) he)
          h.first_size (by positivity) (by positivity)) (norm_nonneg _)) (norm_nonneg _))
    apply ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (term ht.first h.second_size) (term ht.bound h.second))) hh)).trans
    simp only [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith only [pos,mon 1 3 (by decide) (by decide),mon 0 2 (by decide) (by decide)]

#print axioms Loss.output
end Closing.PerturbImplicit

