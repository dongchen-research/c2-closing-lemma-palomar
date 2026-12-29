module

public import ClosingVerification.PassageJets
public import ClosingVerification.PassageClock

@[expose] public section
/-! Actual C² estimates for a solution family of the two oriented
equations. Both derivatives are Fréchet derivatives in the prescribed
boundary parameters, measured in operator norm. -/
namespace Closing.Passage
open Finset
noncomputable section

variable {a ε R : ℝ} {n : ℕ}

theorem oriented {s u f : Seq} (ha : 0 ≤ a) (he : 0 ≤ ε) (hlt : a+2*ε < 1)
    (hn : ∀ i ≤ n, 0 ≤ s i ∧ 0 ≤ u i)
    (hstep : ∀ i < n, s (i+1)+u i ≤ a*(s i+u (i+1)) + 2*ε*(s i+u i) + f i)
    (hb : s 0 + u n + ∑ i ∈ range n, f i ≤ R) :
    mass n (s+u) ≤ R/(1-(a+2*ε)) := by
  have hs := sum_le_sum (s := range n) (fun i hi => hstep i (mem_range.mp hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum] at hs
  have h1 : ∑ i ∈ range n, (s i + u i) ≤ mass n (s+u) :=
    sub_mass (x := s+u) (fun i hi => add_nonneg (hn i hi).1 (hn i hi).2) (by omega)
  have hm : mass n (s+u) = (∑ i ∈ range n, s (i+1)) + s 0 +
      ((∑ i ∈ range n, u i) + u n) := by
    simp only [mass,Pi.add_apply,sum_add_distrib,sum_range_succ' s,sum_range_succ u]
  have h2 : ∑ i ∈ range n, (s i + u (i+1)) ≤ mass n (s+u) := by
    simp only [mass,Pi.add_apply,sum_add_distrib,sum_range_succ s,sum_range_succ' u]
    linarith [(hn n le_rfl).1,(hn 0 (by omega)).2]
  rw [le_div_iff₀ (by linarith : 0 < 1-(a+2*ε))]
  linarith [mul_le_mul_of_nonneg_left h1 he,mul_le_mul_of_nonneg_left h2 ha]

variable {E S U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {s : ℕ → E → S} {u : ℕ → E → U} {f : S × U → S} {g : S × U → U}
    {A : S →L[ℝ] S} {B : U →L[ℝ] U}

def bounds (a ε : ℝ) (n : ℕ) (s : ℕ → E → S) (u : ℕ → E → U) (x : E) : Prop :=
  let q := 1-(a+2*ε)
  (mass n (fun i => ‖s i x‖ + ‖u i x‖) ≤ (‖s 0 x‖ + ‖u n x‖) / q) ∧
  (mass n (fun i => j1 (s i) x + j1 (u i) x) ≤ (j1 (s 0) x + j1 (u n) x) / q) ∧
  (mass n (fun i => j2 (s i) x + j2 (u i) x) ≤
    (j2 (s 0) x + j2 (u n) x + 2*ε*((j1 (s 0) x + j1 (u n) x)/q)^2) / q)

/-- Uniform sum estimates (third-seconds). For affine boundary data
the two endpoint Hessians vanish. -/
theorem estimates (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ a)
    (he : 0 ≤ ε) (hlt : a+2*ε < 1) (hf : Remainder f ε) (hg : Remainder g ε)
    (hs : ∀ i ≤ n, ContDiff ℝ 2 (s i)) (hu : ∀ i ≤ n, ContDiff ℝ 2 (u i))
    (hstep : ∀ i < n, s (i+1) = (A ∘ s i) + (f ∘ pair (s i) (u i)) ∧
      u i = B ∘ (u (i+1) - g ∘ pair (s i) (u i))) (x : E) :
    bounds a ε n s u x := by
  have ha' := (norm_nonneg A).trans ha
  have h₁ (i) (hi : i < n) := stable_bounds ha hf he (hs i hi.le) (hu i hi.le) x
  have h₂ (i) (hi : i < n) := unstable_bounds hb (by linarith) hg he
    (hs i hi.le) (hu i hi.le) (hu (i+1) hi) x
  let q := 1-(a+2*ε)
  have h0 : mass n (fun i => ‖s i x‖ + ‖u i x‖) ≤ (‖s 0 x‖ + ‖u n x‖)/q := by
    refine oriented (s := fun i => ‖s i x‖) (u := fun i => ‖u i x‖) (f := fun _ => 0)
      ha' he hlt (fun _ _ => ⟨norm_nonneg _,norm_nonneg _⟩) ?_ (by simp)
    intro i hi
    have h := (h₁ i hi).1
    have k := (h₂ i hi).1
    rw [← (hstep i hi).1] at h
    rw [← (hstep i hi).2] at k
    linarith
  have h1 : mass n (fun i => j1 (s i) x + j1 (u i) x) ≤ (j1 (s 0) x + j1 (u n) x)/q := by
    refine oriented (s := fun i => j1 (s i) x) (u := fun i => j1 (u i) x) (f := fun _ => 0)
      ha' he hlt (fun _ _ => ⟨j1_nonneg _ _,j1_nonneg _ _⟩) ?_ (by simp)
    intro i hi
    have h := (h₁ i hi).2.1
    have k := (h₂ i hi).2.1
    rw [← (hstep i hi).1] at h
    rw [← (hstep i hi).2] at k
    linarith
  refine ⟨h0,h1,?_⟩
  refine oriented (s := fun i => j2 (s i) x) (u := fun i => j2 (u i) x)
    (f := fun i => 2*ε*(j1 (s i) x + j1 (u i) x)^2)
    ha' he hlt (fun _ _ => ⟨j2_nonneg _ _,j2_nonneg _ _⟩) ?_ ?_
  · intro i hi
    have h := (h₁ i hi).2.2
    have k := (h₂ i hi).2.2
    rw [← (hstep i hi).1] at h
    rw [← (hstep i hi).2] at k
    linarith
  · rw [← mul_sum]
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left
      (sum_sq (fun _ _ => add_nonneg (j1_nonneg _ _) (j1_nonneg _ _)) h1) (by positivity)

#print axioms estimates
end
end Closing.Passage

