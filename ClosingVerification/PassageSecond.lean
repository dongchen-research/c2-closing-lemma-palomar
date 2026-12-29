module

public import ClosingVerification.PassageUniform

@[expose] public section
/-! Differentiate the implicit unstable step twice. The mixed coefficient
of the stable Hessian retains the unstable size factor. -/
namespace Closing.Passage
open ContinuousLinearMap
noncomputable section

variable {E S U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {s : E → S} {u : E → U}

private theorem second_left (L : S →L[ℝ] U) (hs : ContDiff ℝ 2 s) (x v w : E) :
    fderiv ℝ (fderiv ℝ (L ∘ s)) x v w = L (fderiv ℝ (fderiv ℝ s) x v w) := by
  have he : fderiv ℝ (L ∘ s) = (compL ℝ E S U L) ∘ fderiv ℝ s :=
    funext fun y => L.fderiv_comp_left (df hs y)
  rw [he,(compL ℝ E S U L).fderiv_comp_left (ddf hs x)]
  rfl

theorem second_pair (hs : ContDiff ℝ 2 s) (hu : ContDiff ℝ 2 u) (x v w : E) :
    fderiv ℝ (fderiv ℝ (pair s u)) x v w =
      (fderiv ℝ (fderiv ℝ s) x v w,fderiv ℝ (fderiv ℝ u) x v w) := by
  have hp : ContDiff ℝ 2 (pair s u) := hs.prodMk hu
  exact Prod.ext (second_left (fst ℝ S U) hp x v w).symm (second_left (snd ℝ S U) hp x v w).symm

variable {ε a : ℝ} {f : S × U → S}

theorem Plane.second_boundary (h : Plane f ε) (he : 0 ≤ ε)
    (hs : ContDiff ℝ 2 s) (hu : ContDiff ℝ 2 u) (x : E) :
    j2 (f ∘ pair s u) x ≤
      (ε * ‖(s x,u x)‖ * j2 s x + ε * ‖s x‖ * j2 u x) + ε*(j1 s x+j1 u x)^2 := by
  let P := pair s u
  have hp : ContDiff ℝ 2 P := hs.prodMk hu
  have eq : fderiv ℝ (f ∘ P) = fun y =>
      (fderiv ℝ f ∘ P) y ∘L fderiv ℝ P y :=
    funext fun y => fderiv_comp y (df h.smooth _) (df hp _)
  change ‖fderiv ℝ (fderiv ℝ (f ∘ P)) x‖ ≤ _
  rw [eq,fderiv_clm_comp ((ddf h.smooth).comp (df hp) x) (ddf hp x),
    fderiv_comp x (ddf h.smooth _) (df hp _)]
  have hs' := j2_nonneg s x
  have hu' := j2_nonneg u x
  apply opNorm_le_bound _ (by positivity)
  intro v
  change ‖(fderiv ℝ f (P x)) ∘L (fderiv ℝ (fderiv ℝ P) x v) +
    (fderiv ℝ (fderiv ℝ f) (P x) (fderiv ℝ P x v)) ∘L (fderiv ℝ P x)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  apply add_le_add
  · apply opNorm_le_bound _ (by positivity)
    intro w
    let p := fderiv ℝ (fderiv ℝ s) x v w
    let q := fderiv ℝ (fderiv ℝ u) x v w
    have hsp : ‖p‖ ≤ j2 s x * ‖v‖ * ‖w‖ :=
      (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (le_opNorm (fderiv ℝ (fderiv ℝ s) x) v) (norm_nonneg _))
    have huq : ‖q‖ ≤ j2 u x * ‖v‖ * ‖w‖ :=
      (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (le_opNorm (fderiv ℝ (fderiv ℝ u) x) v) (norm_nonneg _))
    have hm : ‖fderiv ℝ f (P x) (p,0)‖ ≤ ε * ‖(s x,u x)‖ * (j2 s x * ‖v‖ * ‖w‖) :=
      (le_opNorm _ _).trans (mul_le_mul (h.linear _)
        (by simpa [Prod.norm_def] using hsp) (norm_nonneg _) (by positivity))
    have hn := (h.complement (s x) (u x) q).trans
      (mul_le_mul_of_nonneg_left huq (by positivity))
    rw [comp_apply,show fderiv ℝ (fderiv ℝ P) x v w = (p,q) from second_pair hs hu x v w,
      show (p,q) = (p,0)+((0:S),q) by simp,map_add]
    refine (norm_add_le _ _).trans ((add_le_add hm hn).trans ?_)
    apply le_of_eq
    ring
  · refine (opNorm_comp_le _ _).trans ?_
    have hd := (le_opNorm (fderiv ℝ (fderiv ℝ f) (P x)) (fderiv ℝ P x v)).trans
      (mul_le_mul (h.second _) (le_opNorm _ _) (norm_nonneg _) he)
    refine (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans ?_
    have hx : ‖fderiv ℝ P x‖ ≤ j1 s x + j1 u x := (pair_bounds hs hu x).2.1
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2)
      (show 0 ≤ ε * ‖v‖ by positivity)]

#print axioms Plane.second_boundary
end
end Closing.Passage

