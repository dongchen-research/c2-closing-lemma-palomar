module

public import ClosingVerification.SaddleMass
public import ClosingVerification.SaddleInvariant

@[expose] public section
/-! Uniform sums for the unique actual family of passages. -/
noncomputable section
namespace Closing.Saddle
open scoped NNReal
open Finset ContinuousLinearMap

variable {n : ℕ} {S U : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]
variable [NormedSpace ℝ S] [NormedSpace ℝ U]
variable {A : S →L[ℝ] S} {B : U ≃L[ℝ] U} {f : S × U → S} {g : S × U → U}
variable {a ε : ℝ≥0}

private theorem zero_second {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (z : E) :
    size .second L z = 0 := by
  have hd : fderiv ℝ L = Function.const E L := funext fun _ => L.fderiv
  rw [size,hd,fderiv_const]
  exact @norm_zero (E →L[ℝ] E →L[ℝ] F) _

/-- The three uniform bounds of Section 4.2. No dimension factor is needed
here, since the chain rule estimates use the operator norm directly. -/
def Estimates (a ε : ℝ) (n : ℕ) (W : ℕ → Family S U) (z : S × U) : Prop :=
  total .pos z W n ≤ (‖z.1‖+‖z.2‖)/(1-a-2*ε) ∧
  total .first z W n ≤ 2/(1-a-2*ε) ∧
  total .second z W n ≤ 2*ε*(2/(1-a-2*ε))^2/(1-a-2*ε)

theorem Regular.estimates (h : Regular A B f g a ε)
    {W : ℕ → Family S U} (hc : ∀ i, ContDiff ℝ 2 (W i))
    (hs : ∀ i < n, ∀ p, W (i+1) p = step A B f g (W i p))
    (hl : sx (W 0) = Prod.fst) (hr : ux (W n) = Prod.snd) (z : S × U) :
    Estimates a ε n W z := by
  have hgap : 0 < 1-(a:ℝ)-2*ε := by linarith [h.gap]
  have h₀ := h.total_bound .pos z hc hs
  have h₁ := h.total_bound .first z hc hs
  have h₂ := h.total_bound .second z hc hs
  rw [hl,hr] at h₀ h₁ h₂
  have hf : size .first (@Prod.fst S U) z ≤ 1 := by
    rw [size,hasFDerivAt_fst.fderiv]
    exact norm_fst_le _ _ _
  have hu : size .first (@Prod.snd S U) z ≤ 1 := by
    rw [size,hasFDerivAt_snd.fderiv]
    exact norm_snd_le _ _ _
  have h₁' : total .first z W n ≤ 2/(1-(a:ℝ)-2*ε) := by
    apply h₁.trans
    apply div_le_div_of_nonneg_right _ hgap.le
    simp only [forcing,sum_const_zero,mul_zero,add_zero]
    linarith
  refine ⟨?_,h₁',?_⟩
  · simpa only [size,forcing,sum_const_zero,mul_zero,add_zero] using h₀
  · have hsum : Passage.mass n (fun i => size .first (W i) z) ≤ 2/(1-(a:ℝ)-2*ε) :=
      (sum_le_sum (s := range (n+1)) (fun i _ => pair_bound .first z (hc i))).trans h₁'
    have hsquare : (∑ i ∈ range n, forcing .second (W i) z) ≤ (2/(1-(a:ℝ)-2*ε))^2 :=
      Passage.sum_sq (x := fun i => size .first (W i) z)
        (fun i _ => size_nonneg _ _ _) hsum
    apply h₂.trans
    apply div_le_div_of_nonneg_right _ hgap.le
    have hl' : size .second (@Prod.fst S U) z = 0 := zero_second (fst ℝ S U) z
    have hr' : size .second (@Prod.snd S U) z = 0 := zero_second (snd ℝ S U) z
    rw [hl',hr',zero_add,zero_add]
    exact mul_le_mul_of_nonneg_left hsquare (by positivity)

def restrictPath (W : S × U → Path n S U) (i : ℕ) : Family S U :=
  fun p => W p ⟨min i n, by omega⟩

/-- A C² family of all solutions, the exact two boundary values, uniqueness
on the full extended chart and estimates uniform in n. -/
theorem Regular.solve [CompleteSpace S] [CompleteSpace U]
    (h : Regular A B f g a ε) (n : ℕ) :
    ∃ W : S × U → Path n S U, ContDiff ℝ 2 W ∧
      (∀ z w, W z = w ↔
        (w 0).1 = z.1 ∧ (w (Fin.last n)).2 = z.2 ∧
        ∀ i : Fin n, w i.succ = step A B f g (w i.castSucc)) ∧
      (∀ z t, (1-((a:ℝ)+ε)) * dist (W z) (W t) ≤ dist z t) ∧
      ∀ z, Estimates a ε n (restrictPath W) z := by
  have hk : a+ε < 1 := by
    change (a:ℝ) + ε < 1
    linarith [h.gap,ε.coe_nonneg]
  obtain ⟨W,hW,hsol,hlip⟩ := passage n h.sa h.ua hk h.fs h.gs h.f1 h.g1
  have hc (i : ℕ) : ContDiff ℝ 2 (restrictPath W i) :=
    (contDiff_pi.mp hW) ⟨min i n,by omega⟩
  have hspec (p) := (hsol p _).mp rfl
  have hs (i : ℕ) (hi : i < n) (p : S × U) :
      restrictPath W (i+1) p = step A B f g (restrictPath W i p) := by
    unfold restrictPath
    simp only [min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi)]
    exact (hspec p).2.2 ⟨i,hi⟩
  have h₀ : sx (restrictPath W 0) = Prod.fst := by
    funext p
    simpa [sx,restrictPath] using (hspec p).1
  have hₙ : ux (restrictPath W n) = Prod.snd := by
    funext p
    simpa [ux,restrictPath,Fin.last] using (hspec p).2.1
  exact ⟨W,hW,hsol,hlip,h.estimates hc hs h₀ hₙ⟩

#print axioms Regular.solve
end Closing.Saddle

