module

public import ClosingVerification.GraphGrowth

@[expose] public section
/-! The linearized step after the five planes have been made invariant.
There is one possible off-diagonal entry, from L to Y. -/
noncomputable section
namespace Closing.Saddle.GraphGrowth
open Filter Topology
set_option maxHeartbeats 1100000
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem linear_zero {f : E → E} (hf : DifferentiableAt ℝ f 0) (v : E)
    (π : E →L[ℝ] F) (h : ∀ t : ℝ, π (f (t • v)) = 0) :
    π (fderiv ℝ f 0 v) = 0 := by
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul] using! (hasDerivAt_id' (0:ℝ)).smul_const v
  have hd := (show HasFDerivAt f (fderiv ℝ f 0) ((0:ℝ) • v) by
    rw [zero_smul]; exact hf.hasFDerivAt).comp_hasDerivAt _ hv
  have hc : HasDerivAt (fun t : ℝ => π (f (t • v))) (π (fderiv ℝ f 0 v)) 0 :=
    π.hasFDerivAt.comp_hasDerivAt _ hd
  rw [funext h] at hc
  exact hc.unique (hasDerivAt_const _ _)

variable {Y L T Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

open ContinuousLinearMap

theorem Invariant.tangent {f : Space Y L T Z → Space Y L T Z}
    (h : Invariant f) (hf : DifferentiableAt ℝ f 0) (x : Space Y L T Z) :
    (x.1 = 0 → (fderiv ℝ f 0 x).1 = 0) ∧
    (x.2 = 0 → (fderiv ℝ f 0 x).2 = 0) ∧
    (x.1.2 = 0 → (fderiv ℝ f 0 x).1.2 = 0) ∧
    (x.2.2 = 0 → (fderiv ℝ f 0 x).2.2 = 0) ∧
    (x.1 = 0 → x.2.1 = 0 → (fderiv ℝ f 0 x).2.1 = 0) := by
  let s := fst ℝ (Y × L) (T × Z)
  let u := snd ℝ (Y × L) (T × Z)
  refine ⟨fun hx => linear_zero hf x s ?_,fun hx => linear_zero hf x u ?_,
    fun hx => linear_zero hf x ((snd ℝ Y L).comp s) ?_,
    fun hx => linear_zero hf x ((snd ℝ T Z).comp u) ?_,
    fun hx hy => linear_zero hf x ((fst ℝ T Z).comp u) ?_⟩
  · intro t; exact (h (t • x)).1.mpr (by simp [hx])
  · intro t; exact (h (t • x)).2.1.mpr (by simp [hx])
  · intro t; exact (h (t • x)).2.2.1.mpr (by simp [hx])
  · intro t; exact (h (t • x)).2.2.2.1.mpr (by simp [hx])
  · intro t; exact ((h (t • x)).2.2.2.2.mpr (by simp [hx,hy])).2

theorem Invariant.triangular {f : Space Y L T Z → Space Y L T Z}
    (h : Invariant f) (hf : DifferentiableAt ℝ f 0) :
    ∃ (B : Y →L[ℝ] Y) (C : L →L[ℝ] Y) (D : L →L[ℝ] L)
      (A : T →L[ℝ] T) (J : Z →L[ℝ] Z), ∀ y l t z,
      fderiv ℝ f 0 ((y,l),t,z) = ((B y+C l,D l),A t,J z) := by
  let s := fst ℝ (Y × L) (T × Z)
  let u := snd ℝ (Y × L) (T × Z)
  let H := fderiv ℝ f 0
  let i := inl ℝ (Y × L) (T × Z)
  let j := inr ℝ (Y × L) (T × Z)
  let B := ((fst ℝ Y L).comp s).comp (H.comp (i.comp (inl ℝ Y L)))
  let C := ((fst ℝ Y L).comp s).comp (H.comp (i.comp (inr ℝ Y L)))
  let D := ((snd ℝ Y L).comp s).comp (H.comp (i.comp (inr ℝ Y L)))
  let A := ((fst ℝ T Z).comp u).comp (H.comp (j.comp (inl ℝ T Z)))
  let J := ((snd ℝ T Z).comp u).comp (H.comp (j.comp (inr ℝ T Z)))
  refine ⟨B,C,D,A,J,?_⟩
  intro y l t z
  have hy := h.tangent hf ((y,0),0)
  have hl := h.tangent hf ((0,l),0)
  have ht := h.tangent hf (0,t,0)
  have hz := h.tangent hf (0,0,z)
  have e₁ : H ((y,0),0) = ((B y,0),0) := Prod.ext (Prod.ext rfl (hy.2.2.1 rfl)) (hy.2.1 rfl)
  have e₂ : H ((0,l),0) = ((C l,D l),0) := Prod.ext rfl (hl.2.1 rfl)
  have e₃ : H (0,t,0) = (0,A t,0) := Prod.ext (ht.1 rfl) (Prod.ext rfl (ht.2.2.2.1 rfl))
  have e₄ : H (0,0,z) = (0,0,J z) :=
    Prod.ext (hz.1 rfl) (Prod.ext (hz.2.2.2.2 rfl rfl) rfl)
  change H ((y,l),t,z) = _
  rw [show ((y,l),t,z) = ((y,0),0) + ((0,l),0) + (0,t,0) + (0,0,z) by
    ext <;> simp, map_add, map_add, map_add, e₁,e₂,e₃,e₄]
  ext <;> simp

#print axioms Invariant.tangent
#print axioms Invariant.triangular
end Closing.Saddle.GraphGrowth
