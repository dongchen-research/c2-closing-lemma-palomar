module

public import ClosingVerification.PassageNormal

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Estimates for the nonlinear weak scalar and fast coordinates of an
oriented saddle passage.  The mixed term comes from the two vanishing
planes on the slice t = 0.  No differentiation of order three is used. -/
noncomputable section
namespace Closing.Saddle.Centered
open Passage Set ContinuousLinearMap
open scoped NNReal
set_option maxHeartbeats 1200000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ε : ℝ≥0} {f : E → F}

theorem derivative_lip (h : Centered f ε) (x y : E) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ ε * ‖x-y‖ :=
  (lipschitzWith_of_nnNorm_fderiv_le (ddf h.smooth) h.second).norm_sub_le x y

theorem derivative_size (h : Centered f ε) (x : E) :
    ‖fderiv ℝ f x‖ ≤ ε * ‖x‖ := by
  simpa only [h.jet,sub_zero] using h.derivative_lip x 0

theorem within_radius (h : Centered f ε) (x y : E) (hy : ‖y‖ ≤ ‖x‖) :
    ‖f x - f y‖ ≤ ε * ‖x‖ * ‖x-y‖ := by
  have ht (z : E) (hz : z ∈ Metric.closedBall 0 ‖x‖) : ‖fderiv ℝ f z‖ ≤ ε*‖x‖ :=
    (h.derivative_size z).trans (mul_le_mul_of_nonneg_left
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz) ε.coe_nonneg)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => df h.smooth z) ht
    (convex_closedBall _ _) (by simpa [Metric.mem_closedBall] using hy)
    (by simp [Metric.mem_closedBall])

/-- Apply the mean value inequality to the increment in the y direction. -/
theorem rectangle (h : Centered f ε) (x y : E) :
    ‖(f (x+y) - f x) - (f y - f 0)‖ ≤ ε * ‖y‖ * ‖x‖ := by
  let g : E → F := fun z => f (z+y) - f z
  have hd (z : E) : HasFDerivAt g (fderiv ℝ f (z+y) - fderiv ℝ f z) z := by
    have ha : HasFDerivAt (fun v : E => v+y) (ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).add_const _
    exact (((df h.smooth (z+y)).hasFDerivAt.comp z ha).sub (df h.smooth z).hasFDerivAt)
  have hl (z : E) : ‖fderiv ℝ g z‖ ≤ ε * ‖y‖ := by
    rw [(hd z).fderiv]
    simpa using h.derivative_lip (z+y) z
  have hu := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hd z).differentiableAt) (fun z _ => hl z)
    (convex_univ (𝕜 := ℝ)) (mem_univ 0) (mem_univ x)
  simpa only [g,zero_add,sub_zero] using hu

theorem derivative_change (h : Centered f ε) (x y v : E) :
    ‖fderiv ℝ f x v - fderiv ℝ f y v‖ ≤ ε * ‖x-y‖ * ‖v‖ :=
  (le_opNorm (fderiv ℝ f x - fderiv ℝ f y) v).trans
    (mul_le_mul_of_nonneg_right (h.derivative_lip x y) (norm_nonneg _))

theorem tangent_vanish (h : Centered f ε) (y v : E) (hz : ∀ a : ℝ, f (y + a • v) = 0) :
    fderiv ℝ f y v = 0 := by
  have hv : HasDerivAt (fun a : ℝ => y + a • v) v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hd : HasFDerivAt f (fderiv ℝ f y) (y + (0:ℝ) • v) := by
    rw [zero_smul,add_zero]
    exact (df h.smooth y).hasFDerivAt
  have ht : HasDerivAt (fun a : ℝ => f (y + a • v)) (fderiv ℝ f y v) 0 :=
    hd.comp_hasDerivAt 0 hv
  rw [funext hz] at ht
  exact ht.unique (hasDerivAt_const _ _)

theorem complement_size (h : Centered f ε) (x y v : E) (hz : ∀ a : ℝ, f (y + a • v) = 0) :
    ‖fderiv ℝ f x v‖ ≤ ε * ‖x-y‖ * ‖v‖ := by
  simpa only [h.tangent_vanish y v hz,sub_zero] using h.derivative_change x y v

theorem project_derivative (h : Centered f ε) (x y v w : E) (hy : ‖y‖ ≤ ‖x‖) :
    ‖fderiv ℝ f x v‖ ≤ ε * ‖x-y‖ * ‖v‖ + ε * ‖x‖ * ‖v-w‖ + ‖fderiv ℝ f y w‖ := by
  refine (norm_le_norm_sub_add _ (fderiv ℝ f y w)).trans (add_le_add ?_ le_rfl)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ f y v) _).trans
    (add_le_add (h.derivative_change x y v) ?_)
  rw [← map_sub]
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((h.derivative_size y).trans (mul_le_mul_of_nonneg_left hy ε.coe_nonneg)) (norm_nonneg _))

variable {Y L T Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {u : Space Y L T Z → Space Y L T Z}

theorem weak_component (h : Centered u ε) : Centered (fun x => (u x).2.1) ε :=
  (h.post (snd ℝ (Y × L) (T × Z)) (norm_snd_le _ _ _)).post (fst ℝ T Z) (norm_fst_le _ _ _)

theorem fast_component (h : Centered u ε) : Centered (fun x => (u x).2.2) ε :=
  (h.post (snd ℝ (Y × L) (T × Z)) (norm_snd_le _ _ _)).post (snd ℝ T Z) (norm_snd_le _ _ _)

theorem strong_component (h : Centered u ε) : Centered (fun x => (u x).1.2) ε :=
  (h.post (fst ℝ (Y × L) (T × Z)) (norm_fst_le _ _ _)).post (snd ℝ Y L) (norm_snd_le _ _ _)

theorem weak_slice (h : Centered u ε) (p : FlatPlanes u) (s : Y × L) (z : Z) :
    ‖(u (s,0,z)).2.1‖ ≤ ε * ‖s‖ * ‖z‖ := by
  have hu : (u (s,0)).2.1 = 0 := by rw [p.u]; rfl
  have hd := h.weak_component.rectangle (0,0,z) (s,0)
  simpa [h.zero,hu,p.fast,Prod.norm_def] using hd

theorem weak_value (h : Centered u ε) (p : FlatPlanes u) (x : Space Y L T Z) :
    ‖(u x).2.1‖ ≤ ε * (‖x‖ * ‖x.2.1‖ + ‖x.1‖ * ‖x.2.2‖) := by
  rcases x with ⟨s,t,z⟩
  have hy : ‖(s,(0:T),z)‖ ≤ ‖(s,t,z)‖ := by
    simp only [Prod.norm_def,norm_zero]
    exact max_le_max le_rfl (max_le_max (norm_nonneg _) le_rfl)
  have ht := h.weak_component.within_radius (s,t,z) (s,0,z) hy
  rw [show ‖(s,t,z) - (s,(0:T),z)‖ = ‖t‖ by simp [Prod.norm_def]] at ht
  rw [mul_add,← mul_assoc,← mul_assoc]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add ht (h.weak_slice p s z))

theorem weak_scalar {u : Space Y L ℝ Z → Space Y L ℝ Z} (h : Centered u ε)
    (p : FlatPlanes u) (s : Y × L) (t : ℝ) (z : Z) :
    |(u (s,t,z)).2.1| ≤ ε * (‖(s,t,z)‖ * |t| + ‖s‖ * ‖z‖) := by
  simpa only [Real.norm_eq_abs] using h.weak_value p (s,t,z)

theorem fast_value (h : Centered u ε) (p : FlatPlanes u) (x : Space Y L T Z) :
    ‖(u x).2.2‖ ≤ ε * ‖x‖ * ‖x.2.2‖ := by
  rcases x with ⟨s,t,z⟩
  have hd := h.fast_component.within_radius (s,t,z) (s,t,0)
    (by simp only [Prod.norm_def,norm_zero]; exact max_le_max le_rfl (max_le_max le_rfl (norm_nonneg _)))
  have hz := p.z (s,t,0) rfl
  simpa [hz,Prod.norm_def] using hd

theorem strong_value (h : Centered u ε) (p : FlatPlanes u) (x : Space Y L T Z) :
    ‖(u x).1.2‖ ≤ ε * ‖x‖ * ‖x.1.2‖ := by
  rcases x with ⟨⟨y,l⟩,v⟩
  have hd := h.strong_component.within_radius ((y,l),v) ((y,0),v)
    (by simp only [Prod.norm_def,norm_zero]; exact max_le_max (max_le_max le_rfl (norm_nonneg _)) le_rfl)
  have hz := p.l ((y,0),v) rfl
  simpa [hz,Prod.norm_def] using hd


theorem weak_slice_derivative (h : Centered u ε) (p : FlatPlanes u)
    (s ds : Y × L) (z dz : Z) :
    ‖fderiv ℝ (fun x => (u x).2.1) (s,0,z) (ds,0,dz)‖ ≤
      ε * ‖z‖ * ‖ds‖ + ε * ‖s‖ * ‖dz‖ := by
  have hs := h.weak_component.complement_size (s,0,z) (s,0) (ds,0) (by
    intro a
    have ht : (u (s + a • ds,0)).2.1 = 0 := by rw [p.u]; rfl
    simpa using ht)
  have hz := h.weak_component.complement_size (s,0,z) (0,0,z) (0,0,dz) (by
    intro a
    simpa using p.fast (z + a • dz))
  rw [show (ds,(0:T),dz) = (ds,(0:T × Z)) + ((0:Y × L),0,dz) by simp,map_add]
  apply (norm_add_le _ _).trans
  exact add_le_add (by simpa [Prod.norm_def] using hs) (by simpa [Prod.norm_def] using hz)

theorem weak_derivative (h : Centered u ε) (p : FlatPlanes u) (x v : Space Y L T Z) :
    ‖fderiv ℝ (fun y => (u y).2.1) x v‖ ≤
      ε * (‖x.2.1‖ * ‖v‖ + ‖x‖ * ‖v.2.1‖ + ‖x.2.2‖ * ‖v.1‖ + ‖x.1‖ * ‖v.2.2‖) := by
  rcases x with ⟨s,t,z⟩
  rcases v with ⟨ds,dt,dz⟩
  have hd := h.weak_component.project_derivative (s,t,z) (s,0,z) (ds,dt,dz) (ds,0,dz)
    (by simp only [Prod.norm_def,norm_zero]; exact max_le_max le_rfl (max_le_max (norm_nonneg _) le_rfl))
  rw [show ‖(s,t,z) - (s,(0:T),z)‖ = ‖t‖ by simp [Prod.norm_def],
    show ‖(ds,dt,dz) - (ds,(0:T),dz)‖ = ‖dt‖ by simp [Prod.norm_def]] at hd
  refine hd.trans ((add_le_add le_rfl (h.weak_slice_derivative p s ds z dz)).trans ?_)
  simp only [mul_add,mul_assoc,add_assoc]
  exact le_rfl

theorem fast_derivative (h : Centered u ε) (p : FlatPlanes u) (x v : Space Y L T Z) :
    ‖fderiv ℝ (fun y => (u y).2.2) x v‖ ≤ ε * ‖x.2.2‖ * ‖v‖ + ε * ‖x‖ * ‖v.2.2‖ := by
  rcases x with ⟨s,t,z⟩
  rcases v with ⟨ds,dt,dz⟩
  have hd := h.fast_component.project_derivative (s,t,z) (s,t,0) (ds,dt,dz) (ds,dt,0)
    (by simp only [Prod.norm_def,norm_zero]; exact max_le_max le_rfl (max_le_max le_rfl (norm_nonneg _)))
  have hz := h.fast_component.tangent_vanish (s,t,0) (ds,dt,0)
    (fun a => p.z _ (by simp))
  simpa [hz,Prod.norm_def] using hd

theorem strong_derivative (h : Centered u ε) (p : FlatPlanes u) (x v : Space Y L T Z) :
    ‖fderiv ℝ (fun y => (u y).1.2) x v‖ ≤ ε * ‖x.1.2‖ * ‖v‖ + ε * ‖x‖ * ‖v.1.2‖ := by
  rcases x with ⟨⟨y,l⟩,w⟩
  rcases v with ⟨⟨dy,dl⟩,dw⟩
  have hd := h.strong_component.project_derivative ((y,l),w) ((y,0),w) ((dy,dl),dw) ((dy,0),dw)
    (by simp only [Prod.norm_def,norm_zero]; exact max_le_max (max_le_max le_rfl (norm_nonneg _)) le_rfl)
  have hz := h.strong_component.tangent_vanish ((y,0),w) ((dy,0),dw)
    (fun a => p.l _ (by simp))
  simpa [hz,Prod.norm_def] using hd

/-- The clipped nonlinear term is also globally Lipschitz in the fast
coordinate, even outside the ball carrying the actual passage. -/
theorem fast_global (h : Centered u ε) (p : FlatPlanes u) (x : Space Y L T Z) :
    ‖(u x).2.2‖ ≤ ε * ‖x.2.2‖ := by
  rcases x with ⟨s,t,z⟩
  have hd := (lipschitzWith_of_nnNorm_fderiv_le (df h.fast_component.smooth)
    h.fast_component.first).norm_sub_le (s,t,z) (s,t,0)
  have hz := p.z (s,t,0) rfl
  simpa [hz,Prod.norm_def] using hd

theorem fast_step (h : Centered u ε) (p : FlatPlanes u) (x : Space Y L T Z)
    {B : Z →L[ℝ] Z} {σ : ℝ} (hb : ‖B‖ ≤ σ) :
    ‖B x.2.2 + (u x).2.2‖ ≤ (σ + ε * ‖x‖) * ‖x.2.2‖ := by
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (h.fast_value p x))

theorem strong_step (h : Centered u ε) (p : FlatPlanes u) (x : Space Y L T Z)
    {B : L →L[ℝ] L} {Λ : ℝ} (hb : ‖B‖ ≤ Λ) :
    ‖B x.1.2 + (u x).1.2‖ ≤ (Λ + ε * ‖x‖) * ‖x.1.2‖ := by
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (h.strong_value p x))

#print axioms weak_scalar
#print axioms weak_derivative
#print axioms fast_global
#print axioms fast_step
#print axioms strong_step
#print axioms fast_derivative
#print axioms strong_derivative
end Closing.Saddle.Centered

