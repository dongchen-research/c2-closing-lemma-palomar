module

public import ClosingVerification.GraphGap

@[expose] public section
/-! The growth graph theorem for a perturbed block diagonal map.
All estimates in the inputs involve only the map, its first two
derivatives and the spectral bounds of the two linear blocks. -/
noncomputable section
namespace Closing.Saddle
open ContinuousLinearMap
open scoped NNReal
set_option maxHeartbeats 1100000

namespace Gap
variable {E F T : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup T]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ T]

theorem lin_zero (P : E →L[ℝ] F) (x : E) : size .second P x = 0 := by
  have hd : fderiv ℝ P = Function.const E P := funext fun _ => P.fderiv
  rw [size,hd,fderiv_const]
  exact @norm_zero (E →L[ℝ] E →L[ℝ] F) _

theorem pre_bound (P : E →L[ℝ] F) (hp : ‖P‖ ≤ 1)
    {f : F → T} {ε : ℝ≥0} (hf : ContDiff ℝ 2 f) (h₀ : f 0 = 0)
    (df : ∀ x, ‖fderiv ℝ f x‖ ≤ ε) (ddf : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ε)
    (x : E) : size .second (f ∘ P) x ≤ ε := by
  apply (size_comp .second x P.contDiff hf h₀ df ddf).trans
  rw [lin_zero, mul_zero,zero_add,forcing,P.fderiv]
  exact mul_le_of_le_one_right ε.coe_nonneg (pow_le_one₀ (norm_nonneg _) hp)

variable {S U : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]
    [NormedSpace ℝ S] [NormedSpace ℝ U] {A : S →L[ℝ] S} {B : U ≃L[ℝ] U}
    {f : S × U → S} {g : S × U → U} {b ε : ℝ≥0}

theorem saddle_row (A : S →L[ℝ] S) (hb : ‖(B.symm : U →L[ℝ] U)‖ ≤ b)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (f₀ : f 0 = 0) (g₀ : g 0 = 0)
    (df : ∀ x, ‖fderiv ℝ f x‖ ≤ ε) (dg : ∀ x, ‖fderiv ℝ g x‖ ≤ ε)
    (ddf : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ε)
    (ddg : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ε) (i : ℕ) :
    LipschitzWith (ε + b*ε) (fderiv ℝ (row (forward A f) (backward B g) i)) := by
  have cs : ContDiff ℝ 2 (forward A f) := (A.contDiff.comp contDiff_fst).add hf
  have cu : ContDiff ℝ 2 (backward B g) :=
    B.symm.contDiff.comp (contDiff_snd.sub (hg.comp contDiff_fst))
  apply lipschitzWith_of_nnNorm_fderiv_le
    (((row_smooth cs cu i).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
  intro x
  let P := fst ℝ (S × U) ((S × U) × (S × U))
  let T := snd ℝ (S × U) ((S × U) × (S × U))
  let Q := (fst ℝ (S × U) (S × U)).comp T
  let W := (snd ℝ S U).comp ((snd ℝ (S × U) (S × U)).comp T)
  let Y := (fst ℝ S U).comp P
  have hp : ‖P‖ ≤ 1 := norm_fst_le _ _ _
  have hq : ‖Q‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hu : size .second ((B.symm : U →L[ℝ] U) ∘ (⇑W - g ∘ Q)) x ≤ b*ε := by
    apply (size_linear .second x (W.contDiff.sub (hg.comp Q.contDiff))
      (B.symm : U →L[ℝ] U) hb).trans
    apply mul_le_mul_of_nonneg_left _ b.coe_nonneg
    apply (size_sub .second x W.contDiff (hg.comp Q.contDiff)).trans
    rw [lin_zero,zero_add]
    exact pre_bound Q hq hg g₀ dg ddg x
  have hy : size .second (fun z => if i = 0 then Y z else forward A f (P z)) x ≤ ε := by
    by_cases hi : i = 0
    · simp only [hi,ite_true]
      rw [lin_zero]; exact ε.coe_nonneg
    · simp only [hi,ite_false]
      apply (size_add .second x (A.comp Y).contDiff (hf.comp P.contDiff)).trans
      rw [lin_zero,zero_add]
      exact pre_bound P hp hf f₀ df ddf x
  have hc : ContDiff ℝ 2 (fun z => if i = 0 then Y z else forward A f (P z)) := by
    by_cases hi : i = 0
    · simp only [hi,ite_true]; exact Y.contDiff
    · simp only [hi,ite_false]; exact cs.comp P.contDiff
  exact (size_pair .second x hc (B.symm.contDiff.comp
    (W.contDiff.sub (hg.comp Q.contDiff)))).trans (add_le_add hy hu)
end Gap

variable {S U : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]
    [NormedSpace ℝ S] [NormedSpace ℝ U] [CompleteSpace S] [CompleteSpace U]
    {A : S →L[ℝ] S} {B : U ≃L[ℝ] U}
    {f : S × U → S} {g : S × U → U} {s : ℝ} {a b ε : ℝ≥0}

/-- The spectral gap in Section 4.1. Both weights, including the case
of a growing trajectory, give a graph with two continuous derivatives. -/
theorem block_graph_general (hs : 0 < s) (ha : ‖A‖ ≤ a) (hb : ‖(B.symm : U →L[ℝ] U)‖ ≤ b)
    (h₁ : (a:ℝ) + ε < s) (h₂ : (b:ℝ) * (max s (s^2) + ε) < 1)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (f₀ : f 0 = 0) (g₀ : g 0 = 0)
    (df : ∀ x, ‖fderiv ℝ f x‖ ≤ ε) (dg : ∀ x, ‖fderiv ℝ g x‖ ≤ ε)
    (ddf : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ε)
    (ddg : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ε) :
    ∃ φ : S → U, ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧ (fderiv ℝ g 0 = 0 → HasFDerivAt φ (0 : S →L[ℝ] U) 0) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤
        (ε + (b:ℝ)*ε)*(max 1 (max s s⁻¹))^2 /
          (1-max (((a:ℝ)+ε)/s) ((b:ℝ)*(max s (s^2)+ε)))) ∧
      (∀ x y, dist (φ x) (φ y) ≤ (b:ℝ)*ε/(1-b*s) * dist x y) ∧
      (∀ x : S × U, x.2 = φ x.1 ↔ Growth s (fun i => (step A B f g)^[i] x)) ∧
      (∀ x, (step A B f g x).2 = φ (step A B f g x).1 ↔ x.2 = φ x.1) := by
  let v := max s (s^2)
  have hv : s ≤ v := le_max_left _ _
  have hv' : s^2 ≤ v := le_max_right _ _
  let K : ℝ≥0 := ⟨max (((a:ℝ)+ε)/s) ((b:ℝ)*(v+ε)), le_max_of_le_left (by positivity)⟩
  have hk : K < 1 := by
    change max (((a:ℝ)+ε)/s) ((b:ℝ)*(v+ε)) < 1
    exact max_lt (by rwa [div_lt_iff₀ hs,one_mul]) h₂
  have hl : (a:ℝ)+ε ≤ K*s := (div_le_iff₀ hs).mp (le_max_left _ _)
  have hr : (b:ℝ)*(v+ε) ≤ K := le_max_right _ _
  have lf := lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable (by norm_num)) df
  have lg := lipschitzWith_of_nnNorm_fderiv_le (hg.differentiable (by norm_num)) dg
  have gp := gap_estimates hs hk ha hb f₀ g₀ lf lg hl
    ((mul_le_mul_of_nonneg_left (add_le_add_left hv _) b.coe_nonneg).trans hr)
  have gp' := gap_estimates (hs.trans_le hv) hk ha hb f₀ g₀ lf lg
    (hl.trans (mul_le_mul_of_nonneg_left hv K.coe_nonneg)) hr
  have cs : ContDiff ℝ 2 (forward A f) := (A.contDiff.comp contDiff_fst).add hf
  have cu : ContDiff ℝ 2 (backward B g) :=
    B.symm.contDiff.comp (contDiff_snd.sub (hg.comp contDiff_fst))
  have he (x : ℝ) (hx : x ≤ v) : (b:ℝ)*x < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hx.trans (le_add_of_nonneg_right ε.coe_nonneg))
      b.coe_nonneg) h₂
  have graph := gp.smooth_of_rows cs cu gp' hv hv'
    (Gap.saddle_row A hb hf hg f₀ g₀ df dg ddf ddg)
  refine ⟨gp.graph,graph.1,gp.origin,
    fun dg₀ => gp.tangent hb hg g₀ dg₀ ddg (he _ hv) (he _ hv'),?_,gp.small_lip hb lg (he _ hv),
    gp.criterion,gp.invariant⟩
  intro x
  have hx := graph.2 x
  rw [NNReal.coe_add, NNReal.coe_mul] at hx
  exact hx

theorem block_graph (hs : 0 < s) (ha : ‖A‖ ≤ a) (hb : ‖(B.symm : U →L[ℝ] U)‖ ≤ b)
    (h₁ : (a:ℝ) + ε < s) (h₂ : (b:ℝ) * (max s (s^2) + ε) < 1)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (f₀ : f 0 = 0) (g₀ : g 0 = 0)
    (dg₀ : fderiv ℝ g 0 = 0)
    (df : ∀ x, ‖fderiv ℝ f x‖ ≤ ε) (dg : ∀ x, ‖fderiv ℝ g x‖ ≤ ε)
    (ddf : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ε)
    (ddg : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ε) :
    ∃ φ : S → U, ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧ HasFDerivAt φ (0 : S →L[ℝ] U) 0 ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤
        (ε + (b:ℝ)*ε)*(max 1 (max s s⁻¹))^2 /
          (1-max (((a:ℝ)+ε)/s) ((b:ℝ)*(max s (s^2)+ε)))) ∧
      (∀ x y, dist (φ x) (φ y) ≤ (b:ℝ)*ε/(1-b*s) * dist x y) ∧
      (∀ x : S × U, x.2 = φ x.1 ↔ Growth s (fun i => (step A B f g)^[i] x)) ∧
      (∀ x, (step A B f g x).2 = φ (step A B f g x).1 ↔ x.2 = φ x.1) := by
  obtain ⟨φ,hφ,hz,ht,k⟩ := block_graph_general hs ha hb h₁ h₂ hf hg f₀ g₀ df dg ddf ddg
  exact ⟨φ,hφ,hz,ht dg₀,k⟩

#print axioms block_graph_general
#print axioms block_graph
end Closing.Saddle

