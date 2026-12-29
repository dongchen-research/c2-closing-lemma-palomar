module

public import ClosingVerification.SaddleLinear

@[expose] public section
/-! Criterion for C² regularity of the infinite graph solely in terms of
one-step estimates and derivatives. The two variations are constructed
in their respective weighted spaces by contraction. -/
noncomputable section
namespace Closing.Saddle.Gap
open Local
open scoped NNReal
variable {S U : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]
variable [NormedSpace ℝ S] [NormedSpace ℝ U]
variable {s : ℝ} {K : ℝ≥0} {g : S × U → S} {h : (S × U) × U → U}
variable [CompleteSpace S] [CompleteSpace U]

theorem smooth_graph_control
    {J : Operator S (S →L[ℝ] S × U)}
    {L : S → (ℕ → S →L[ℝ] S × U) → (ℕ → S →L[ℝ] S →L[ℝ] S × U) →
      ℕ → S →L[ℝ] S →L[ℝ] S × U}
    {v : ℕ → ℝ} {k' D : ℝ}
    (a : Gap s K g h) (major : ∀ i, s^i ≤ v i) (hd : 0 ≤ D)
    (secondWeight : Estimate (recurrence g h) v k')
    (one : ∀ p Z, (∀ i, ‖Z i‖ ≤ s^i * 1) → ∀ i, ‖J p Z i‖ ≤ s^i * 1)
    (diff : ∀ p t Z Y, (∀ i, ‖Z i‖ ≤ s^i * 1) →
      (∀ i, ‖Y i - Z i‖ ≤ v i * (D * ‖t-p‖)) →
      ∀ i, ‖J t Y i - J p Z i‖ ≤ v i * (D * ‖t-p‖))
    (lin : ∀ p (Z : ℕ → S →L[ℝ] S × U) i, HasFDerivAt
      (fun t => recurrence g h t (fun j => a.path p j + Z j (t-p)) i) (J p Z i) p)
    (linV : ∀ (V : S → ℕ → S →L[ℝ] S × U),
      (∀ p i, HasFDerivAt (fun t => a.path t i) (V p i) p) →
      ∀ p (Y : ℕ → S →L[ℝ] S →L[ℝ] S × U) i, HasFDerivAt (fun t => J t (fun j => V p j + Y j (t-p)) i) (L p (V p) Y i) p)
    (contW : ∀ (V : S → ℕ → S →L[ℝ] S × U), (∀ i, Continuous (fun p => V p i)) →
      ∀ p Y i, ContinuousAt (fun t => L t (V t) Y i) p) :
    ContDiff ℝ 2 a.graph ∧ (∀ x, ‖fderiv ℝ (fderiv ℝ a.graph) x‖ ≤ v 0 * D) := by
  have eJ := a.estimate.linearized a.path lin
  have eJ' := secondWeight.linearized a.path lin
  choose V solV bound using fun p => bounded_solution eJ p zero_le_one (one p)
  have lipV (p t : S) (i : ℕ) : ‖V t i - V p i‖ ≤ v i * D * ‖t-p‖ := by
    have bd (q : S) (j : ℕ) : ‖V q j‖ ≤ v j := by
      simpa using (bound q j).trans (mul_le_mul_of_nonneg_right (major j) zero_le_one)
    have b (j : ℕ) : ‖V t j - V p j‖ ≤ v j * 2 := by
      rw [mul_two]
      exact (norm_sub_le _ _).trans (add_le_add (bd t j) (bd p j))
    rw [mul_assoc]
    refine comparison eJ' t (solV t) (by norm_num : (0:ℝ) ≤ 2) b (by positivity) ?_ i
    intro Y hY j
    rw [solV p j]
    exact diff p t _ _ (bound p) hY j
  have contV (i : ℕ) : Continuous (fun p => V p i) := by
    have hl : LipschitzWith ⟨v i * D,mul_nonneg (eJ'.pos i).le hd⟩ (fun p => V p i) :=
      lipschitzWith_iff_dist_le_mul.mpr fun x y => by
        rw [dist_eq_norm,dist_eq_norm]
        exact lipV y x i
    exact hl.continuous
  have hlin (p : S) (i : ℕ) : HasFDerivAt
      (fun t => recurrence g h t (affine a.path V p t) i) (V p i) p := by
    convert lin p (V p) i using 1
    · rfl
    · exact solV p i
  have hder := derivative_coord a.estimate a.path_eq zero_le_one a.path_lip bound hlin
  have eL : Estimate (fun p => L p (V p)) v k' := eJ'.linearized V (linV V hder)
  have two (p : S) (Y : ℕ → S →L[ℝ] S →L[ℝ] S × U) (hy : ∀ i, ‖Y i‖ ≤ v i * D) :
      ∀ i, ‖L p (V p) Y i‖ ≤ v i * D :=
    preserve_bound (X := V) (J := fun q => L q (V q)) eJ' hd (linV V hder)
      (fun q t Z => diff q t (V q) Z (bound q)) p Y hy
  choose W solW boundW using fun p => bounded_solution eL p hd (two p)
  have hlinV (p : S) (i : ℕ) : HasFDerivAt (fun t => J t (affine V W p t) i) (W p i) p := by
    convert linV V hder p (W p) i using 1
    · rfl
    · exact solW p i
  have hC := graph_contDiff a eJ' eL solV solW hd bound lipV boundW hlin hlinV
    (fun p i => contW V contV p (W p) i)

  refine ⟨hC,fun p => ?_⟩
  have he : a.graph = fun z => (a.path z 0).2 := by funext z; simp [graph,path,up]
  let π := ContinuousLinearMap.snd ℝ S U
  have hV : ∀ z, fderiv ℝ a.graph z = π.comp (V z 0) := by
    intro z
    rw [he]
    exact (π.hasFDerivAt.comp z (hder z 0)).fderiv
  have hh := (hC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p
  refine hh.hasFDerivAt.le_of_lip' (mul_nonneg (eJ'.pos 0).le hd) (Filter.Eventually.of_forall ?_)
  intro t
  rw [hV, hV, ← ContinuousLinearMap.comp_sub]
  exact (π.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (ContinuousLinearMap.norm_snd_le ℝ S U)).trans (lipV p t 0))

theorem smooth_graph
    {J : Operator S (S →L[ℝ] S × U)}
    {L : S → (ℕ → S →L[ℝ] S × U) → (ℕ → S →L[ℝ] S →L[ℝ] S × U) →
      ℕ → S →L[ℝ] S →L[ℝ] S × U}
    {v : ℕ → ℝ} {k' D : ℝ}
    (a : Gap s K g h) (major : ∀ i, s^i ≤ v i) (hd : 0 ≤ D)
    (secondWeight : Estimate (recurrence g h) v k')
    (one : ∀ p Z, (∀ i, ‖Z i‖ ≤ s^i * 1) → ∀ i, ‖J p Z i‖ ≤ s^i * 1)
    (diff : ∀ p t Z Y, (∀ i, ‖Z i‖ ≤ s^i * 1) →
      (∀ i, ‖Y i - Z i‖ ≤ v i * (D * ‖t-p‖)) →
      ∀ i, ‖J t Y i - J p Z i‖ ≤ v i * (D * ‖t-p‖))
    (lin : ∀ p (Z : ℕ → S →L[ℝ] S × U) i, HasFDerivAt
      (fun t => recurrence g h t (fun j => a.path p j + Z j (t-p)) i) (J p Z i) p)
    (linV : ∀ (V : S → ℕ → S →L[ℝ] S × U),
      (∀ p i, HasFDerivAt (fun t => a.path t i) (V p i) p) →
      ∀ p (Y : ℕ → S →L[ℝ] S →L[ℝ] S × U) i, HasFDerivAt (fun t => J t (fun j => V p j + Y j (t-p)) i) (L p (V p) Y i) p)
    (contW : ∀ (V : S → ℕ → S →L[ℝ] S × U), (∀ i, Continuous (fun p => V p i)) →
      ∀ p Y i, ContinuousAt (fun t => L t (V t) Y i) p) :
    ContDiff ℝ 2 a.graph := by
  exact (a.smooth_graph_control major hd secondWeight one diff lin linV contW).1

#print axioms smooth_graph_control
#print axioms smooth_graph
end Closing.Saddle.Gap

