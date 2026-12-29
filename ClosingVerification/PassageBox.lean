module

public import ClosingVerification.PassageMark

@[expose] public section
/-! First variation in the two scales of a mark box. -/
namespace Closing.Passage
open Real ContinuousLinearMap
noncomputable section
variable {E F S U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {ε a b q R : ℝ} {f : S × U → S} {g : S × U → U}
    {A : S →L[ℝ] S} {B : U ≃L[ℝ] U} {n : ℕ}
    {W : S × U → Saddle.Path n S U}

theorem split_first {P : S × U → F} {s : E → S} {u : E → U}
    (hp : ContDiff ℝ 2 P) (hs : ContDiff ℝ 2 s) (hu : ContDiff ℝ 2 u) (x : E) :
    j1 (P ∘ pair s u) x ≤ j1 P (s x,u x)*j1 s x +
      j1 (P ∘ Slice (s x)) (u x)*j1 u x := by
  let y := (s x,u x)
  have hid : fderiv ℝ (P ∘ Slice (s x)) (u x) = (fderiv ℝ P y) ∘L inr ℝ S U := by
    have hd : HasFDerivAt (Slice (s x)) (inr ℝ S U) (u x) :=
      (hasFDerivAt_const (𝕜 := ℝ) (s x) (u x)).prodMk (hasFDerivAt_id _)
    exact ((df hp y).hasFDerivAt.comp (u x) hd).fderiv
  have hn := j1_nonneg s x
  have hn' := j1_nonneg u x
  have hm := j1_nonneg P y
  have hm' := j1_nonneg (P ∘ Slice (s x)) (u x)
  have hx : ContDiff ℝ 2 (pair s u) := hs.prodMk hu
  unfold j1
  rw [fderiv_comp x (df hp _) (df hx _)]
  apply opNorm_le_bound _ (by positivity)
  intro v
  have hd : fderiv ℝ (pair s u) x v = (fderiv ℝ s x v,0) +
      (inr ℝ S U) (fderiv ℝ u x v) := by
    have he : fderiv ℝ (pair s u) x = (fderiv ℝ s x).prod (fderiv ℝ u x) :=
      ((df hs x).hasFDerivAt.prodMk (df hu x).hasFDerivAt).fderiv
    simp [he]
  rw [comp_apply,hd,map_add,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_assoc]
    refine (le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa [Prod.norm_def] using (le_opNorm (fderiv ℝ s x) v)
  · rw [mul_assoc]
    conv_lhs => change ‖((fderiv ℝ P y) ∘L (inr ℝ S U)) (fderiv ℝ u x v)‖
    rw [← hid]
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _))
theorem solved.scaled (h : solved A B f g W) (hc : ContDiff ℝ 2 W)
    (H : Blocks A (B.symm : U →L[ℝ] U) f g a b q ε)
    {s : E → S} {u : E → U} (hs : ContDiff ℝ 2 s) (hu : ContDiff ℝ 2 u)
    (x : E) (hr : ‖s x‖ + ‖u x‖ + 2 ≤ (1-(q+2*ε))*R)
    (hR : 0 ≤ R) (ht : a*ε*R ≤ 1/2) (i : ℕ) (hi : i ≤ n) :
    j1 (sAt W i ∘ pair s u) x ≤
      (stableFactor ε b R * b^i)*j1 s x +
      (exp (ε*R/b) * (ε * (stableFactor ε b R * unstableFactor ε a R) / b *
        b^i * (a^(n-i) * (a/(1-a))))) * j1 u x := by
  have hp := (h.decay hc H (s x,u x) hr ht i hi).1
  have hm := h.exit_mixed hc H (s x) (u x) (by linarith) hR ht i hi
  refine (split_first ((h.family hc).cs i hi) hs hu x).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (norm_nonneg _)).trans hp)
      (j1_nonneg _ _)
  · exact mul_le_mul_of_nonneg_right hm (j1_nonneg _ _)

#print axioms solved.scaled
#print axioms split_first
end
end Closing.Passage
