module

public import ClosingVerification.SaddleJet
public import ClosingVerification.PassageSums

@[expose] public section
/-! Sum estimates for actual saddle coordinates. The right side in
the backwards step has Uᵢ₊₁. Its sum over the interior edges is
bounded separately before the terms are absorbed. -/
noncomputable section
namespace Closing.Saddle
open scoped NNReal
open Finset ContinuousLinearMap

variable {n : ℕ}

private theorem absorb {s u f : ℕ → ℝ} {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hlt : a + e < 1) (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, 0 ≤ u i)
    (h : ∀ i < n, s (i+1) + u i ≤ a*(s i + u (i+1)) + e*(s i + u i) + e*f i) :
    Passage.mass n (s+u) ≤ (s 0 + u n + e*(∑ i ∈ range n, f i)) / (1-a-e) := by
  have hh := sum_le_sum (s := range n) fun i hi => h i (mem_range.mp hi)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_add_distrib,sum_add_distrib] at hh
  have hm : Passage.mass n (s+u) = (∑ i ∈ range n, s (i+1)) + s 0 +
      ((∑ i ∈ range n, u i) + u n) := by
    simp only [Passage.mass,Pi.add_apply,sum_add_distrib,sum_range_succ' s,sum_range_succ u]
  have h₁ : (∑ i ∈ range n, s i) + (∑ i ∈ range n, u (i+1)) ≤ Passage.mass n (s+u) := by
    simp only [Passage.mass,Pi.add_apply,sum_add_distrib,sum_range_succ s,sum_range_succ' u]
    exact add_le_add (le_add_of_nonneg_right (hs _)) (le_add_of_nonneg_right (hu _))
  have h₂ : (∑ i ∈ range n, s i) + (∑ i ∈ range n, u i) ≤ Passage.mass n (s+u) := by
    simp only [Passage.mass,Pi.add_apply,sum_add_distrib,sum_range_succ]
    exact add_le_add (le_add_of_nonneg_right (hs _)) (le_add_of_nonneg_right (hu _))
  rw [le_div_iff₀ (by linarith : 0 < 1-a-e)]
  linarith only [hh,hm,mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ he]

variable {S U : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]
variable [NormedSpace ℝ S] [NormedSpace ℝ U]
variable {A : S →L[ℝ] S} {B : U ≃L[ℝ] U} {f : S × U → S} {g : S × U → U}
variable {a ε : ℝ≥0}

structure Regular (A : S →L[ℝ] S) (B : U ≃L[ℝ] U)
    (f : S × U → S) (g : S × U → U) (a ε : ℝ≥0) : Prop where
  sa : ‖A‖ ≤ a
  ua : ‖(B.symm : U →L[ℝ] U)‖ ≤ a
  gap : (a:ℝ) + 2*ε < 1
  fs : ContDiff ℝ 2 f
  gs : ContDiff ℝ 2 g
  f0 : f 0 = 0
  g0 : g 0 = 0
  f1 : ∀ x, ‖fderiv ℝ f x‖ ≤ ε
  g1 : ∀ x, ‖fderiv ℝ g x‖ ≤ ε
  f2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ε
  g2 : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ε

abbrev Family (S U : Type*) := S × U → S × U

def sx (W : Family S U) := fun z => (W z).1
def ux (W : Family S U) := fun z => (W z).2

theorem pair_bound (j : Order) (z : S × U) {W : Family S U} (hc : ContDiff ℝ 2 W) :
    size j W z ≤ size j (sx W) z + size j (ux W) z :=
  size_pair j z hc.fst hc.snd

theorem Regular.local_bound (h : Regular A B f g a ε) (j : Order) (z : S × U)
    {X Y : Family S U} (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y)
    (hxy : ∀ p, Y p = step A B f g (X p)) :
    size j (sx Y) z + size j (ux X) z ≤
      a * (size j (sx X) z + size j (ux Y) z) +
      2*ε * (size j (sx X) z + size j (ux X) z) + 2*ε * forcing j X z := by
  let C := (B.symm : U →L[ℝ] U)
  have ex : sx Y = A ∘ sx X + f ∘ X := funext fun p => congrArg Prod.fst (hxy p)
  have eu : ux X = C ∘ (ux Y - g ∘ X) := by
    funext p
    change (X p).2 = B.symm ((Y p).2 - g (X p))
    rw [hxy,step,add_sub_cancel_right,B.symm_apply_apply]
  have hf := size_comp j z hx h.fs h.f0 h.f1 h.f2
  have hg := size_comp j z hx h.gs h.g0 h.g1 h.g2
  have hst := (size_add j z (A.contDiff.comp (show ContDiff ℝ 2 (sx X) from hx.fst))
    (h.fs.comp hx)).trans (add_le_add (size_linear j z hx.fst A h.sa) hf)
  have hsub := size_sub j z (show ContDiff ℝ 2 (ux Y) from hy.snd) (h.gs.comp hx)
  have hu := (size_linear j z ((show ContDiff ℝ 2 (ux Y) from hy.snd).sub (h.gs.comp hx))
    C h.ua).trans (mul_le_mul_of_nonneg_left hsub a.coe_nonneg)
  have ha : (a:ℝ) ≤ 1 := by linarith [h.gap,ε.coe_nonneg]
  have hq := mul_le_of_le_one_left (size_nonneg j (g ∘ X) z) ha
  have hp := mul_le_mul_of_nonneg_left (pair_bound j z hx) ε.coe_nonneg
  conv_lhs => rw [ex,eu]
  linarith! only [hst,hu,hg,hq,hp]

def total (j : Order) (z : S × U) (W : ℕ → Family S U) (n : ℕ) :=
  Passage.mass n (fun i => size j (sx (W i)) z + size j (ux (W i)) z)

theorem Regular.total_bound (h : Regular A B f g a ε) (j : Order) (z : S × U)
    {W : ℕ → Family S U} (hc : ∀ i, ContDiff ℝ 2 (W i))
    (hs : ∀ i < n, ∀ p, W (i+1) p = step A B f g (W i p)) :
    total j z W n ≤
      (size j (sx (W 0)) z + size j (ux (W n)) z +
        2*ε*(∑ i ∈ range n, forcing j (W i) z)) / (1-a-2*ε) :=
  absorb (s := fun i => size j (sx (W i)) z) (u := fun i => size j (ux (W i)) z)
    (f := fun i => forcing j (W i) z) a.coe_nonneg (by positivity : 0 ≤ 2*(ε:ℝ))
    h.gap (fun _ => size_nonneg _ _ _) (fun _ => size_nonneg _ _ _)
    (fun i hi => h.local_bound j z (hc i) (hc _) (hs i hi))

#print axioms Regular.total_bound
end Closing.Saddle

