module

public import ClosingVerification.PassageSolution

@[expose] public section
/-! Preservation of a coordinate plane gives the mixed small factor.
These estimates apply to any of the four oriented blocks. -/
namespace Closing.Passage
open ContinuousLinearMap
noncomputable section
variable {E S U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {ε a : ℝ} {f : S × U → S}

structure Plane (f : S × U → S) (ε : ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  vanishes : ∀ y : U, f (0,y) = 0
  jet : fderiv ℝ f 0 = 0
  second : ∀ x, j2 f x ≤ ε

theorem Plane.lip (h : Plane f ε) (x y : S × U) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ ε * ‖x-y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => ddf h.smooth z) (fun z _ => h.second z)
    (convex_univ) (Set.mem_univ y) (Set.mem_univ x)

theorem Plane.linear (h : Plane f ε) (x : S × U) :
    ‖fderiv ℝ f x‖ ≤ ε * ‖x‖ := by
  simpa only [h.jet,sub_zero] using h.lip x 0

theorem Plane.value (h : Plane f ε) (he : 0 ≤ ε) (s : S) (u : U) :
    ‖f (s,u)‖ ≤ ε * ‖(s,u)‖ * ‖s‖ := by
  have hx : (s,u) ∈ Metric.closedBall 0 ‖(s,u)‖ := by simp [Metric.mem_closedBall]
  have hy : ((0:S),u) ∈ Metric.closedBall 0 ‖(s,u)‖ := by
    simp [Metric.mem_closedBall, Prod.norm_def]
  have ht := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => df h.smooth z)
    (fun z hz => (h.linear z).trans (mul_le_mul_of_nonneg_left
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz) he))
    (convex_closedBall (0:S × U) ‖(s,u)‖) hy hx
  simpa [h.vanishes,Prod.norm_def] using ht

theorem Plane.complement (h : Plane f ε) (s : S) (u w : U) :
    ‖fderiv ℝ f (s,u) (0,w)‖ ≤ ε*‖s‖*‖w‖ := by
  let I : U →L[ℝ] S × U := inr ℝ S U
  have he : f ∘ I = fun _ => 0 := funext h.vanishes
  have hm := fderiv_comp u (df h.smooth (I u)) I.differentiableAt
  rw [he,fderiv_const_apply,I.fderiv] at hm
  have hz : fderiv ℝ f (0,u) (0,w) = 0 := by
    change (fderiv ℝ f (I u) ∘L I) w = 0
    rw [← hm]
    rfl
  have hh := le_opNorm (fderiv ℝ f (s,u) - fderiv ℝ f (0,u)) ((0:S),w)
  rw [sub_apply,hz,sub_zero] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_right (h.lip _ _) (norm_nonneg _))
  simpa [Prod.norm_def] using hh'

theorem Plane.boundary (h : Plane f ε) (he : 0 ≤ ε)
    {s : E → S} {u : E → U} (hs : ContDiff ℝ 2 s) (hu : ContDiff ℝ 2 u) (x : E) :
    j1 (f ∘ pair s u) x ≤ ε * ‖(s x,u x)‖ * j1 s x + ε*‖s x‖*j1 u x := by
  unfold j1 pair
  rw [fderiv_comp _ (df h.smooth _) (df (hs.prodMk hu) _),
    (df hs x).fderiv_prodMk (df hu x)]
  apply opNorm_le_bound _ (by positivity)
  intro v
  let p := fderiv ℝ s x v
  let q := fderiv ℝ u x v
  have hp : ‖p‖ ≤ ‖fderiv ℝ s x‖ * ‖v‖ := le_opNorm _ _
  have hq : ‖q‖ ≤ ‖fderiv ℝ u x‖ * ‖v‖ := le_opNorm _ _
  change ‖fderiv ℝ f (s x,u x) (p,q)‖ ≤ _
  rw [show (p,q) = (p,0)+((0:S),q) by simp,map_add,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (le_opNorm _ _).trans ?_
    rw [mul_assoc (ε * ‖(s x,u x)‖)]
    exact mul_le_mul (h.linear _) (by simpa [Prod.norm_def] using hp) (norm_nonneg _) (by positivity)
  · rw [mul_assoc (ε * ‖s x‖)]
    exact (h.complement _ _ _).trans (mul_le_mul_of_nonneg_left hq (by positivity))

/-- The exact rate α applies simultaneously to the block and its
first boundary derivative. In reverse time j counts steps from the
unstable boundary. R is the sum-norm budget of the full path. -/
theorem Plane.cross {s : ℕ → E → S} {u : ℕ → E → U} {A : S →L[ℝ] S}
    {n i : ℕ} {R : ℝ} (h : Plane f ε) (ha : 0 < a) (hA : ‖A‖ ≤ a) (he : 0 ≤ ε)
    (hs : ∀ j ≤ n, ContDiff ℝ 2 (s j)) (hu : ∀ j ≤ n, ContDiff ℝ 2 (u j))
    (hstep : ∀ j < n, s (j+1) = (A ∘ s j) + (f ∘ pair (s j) (u j))) (x : E)
    (hr : mass n (fun j => ‖(s j x,u j x)‖ + j1 (u j) x) ≤ R) (hi : i ≤ n) :
    ‖s i x‖ + j1 (s i) x ≤ Real.exp (ε*R/a) * (a^i * (‖s 0 x‖ + j1 (s 0) x)) := by
  refine cross_first (v := fun j => ‖s j x‖) (dv := fun j => j1 (s j) x)
    (x := fun j => ‖(s j x,u j x)‖) (dx := fun j => j1 (u j) x) ha he
    (fun _ _ => ⟨norm_nonneg _,j1_nonneg _ _⟩)
    (fun _ _ => ⟨norm_nonneg _,j1_nonneg _ _⟩) ?_ ?_ hr hi
  · intro j hj
    rw [hstep j hj,add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
      (h.value he (s j x) (u j x)))
  · intro j hj
    have cs := hs j hj.le
    have cu := hu j hj.le
    have cp : ContDiff ℝ 2 (f ∘ pair (s j) (u j)) := h.smooth.comp (cs.prodMk cu)
    rw [hstep j hj,add_mul,add_assoc]
    exact (j1_add (A.contDiff.comp cs) cp x).trans (add_le_add
      ((j1_left A cs x).trans (mul_le_mul_of_nonneg_right hA (j1_nonneg _ _)))
      (h.boundary he cs cu x))

#print axioms Plane.cross
#print axioms Plane.boundary
end
end Closing.Passage

