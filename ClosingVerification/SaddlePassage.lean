module

public import ClosingVerification.SaddleBoundary

@[expose] public section
/-! Apply the finite-length boundary solve to the two oriented saddle
equations with globally small C² remainders. -/
noncomputable section
namespace Closing.Saddle
open scoped NNReal
variable {S U : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]
variable [NormedSpace ℝ S] [NormedSpace ℝ U]

def forward (A : S →L[ℝ] S) (f : S × U → S) (p : S × U) := A p.1 + f p
def backward (B : U ≃L[ℝ] U) (g : S × U → U) (p : (S × U) × U) :=
  B.symm (p.2 - g p.1)

def step (A : S →L[ℝ] S) (B : U ≃L[ℝ] U) (f : S × U → S) (g : S × U → U)
    (p : S × U) := (A p.1 + f p, B p.2 + g p)

variable {A : S →L[ℝ] S} {B : U ≃L[ℝ] U} {f : S × U → S} {g : S × U → U}
variable {a ε : ℝ≥0}

omit [NormedSpace ℝ U] in
theorem forward_bound (ha : ‖A‖ ≤ a) (hf : LipschitzWith ε f) (p q : S × U) :
    dist (forward A f p) (forward A f q) ≤ ((a:ℝ)+ε)*dist p q := by
  have hA : dist (A p.1) (A q.1) ≤ (a:ℝ)*dist p q := by
    rw [dist_eq_norm, ← map_sub]
    refine (A.le_opNorm _).trans (mul_le_mul ha ?_ (norm_nonneg _) a.coe_nonneg)
    rw [← dist_eq_norm]
    exact le_max_left _ _
  rw [add_mul]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add hA (hf.dist_le_mul _ _))

omit [NormedSpace ℝ S] in
theorem backward_bound (hb : ‖(B.symm : U →L[ℝ] U)‖ ≤ a) (hg : LipschitzWith ε g)
    (p q : S × U) (u v : U) :
    dist (backward B g (p,u)) (backward B g (q,v)) ≤
      (a:ℝ) * (dist u v + (ε:ℝ)*dist p q) := by
  let C := (B.symm : U →L[ℝ] U)
  change dist (C (u-g p)) (C (v-g q)) ≤ _
  rw [dist_eq_norm,← map_sub]
  refine (C.le_opNorm _).trans (mul_le_mul hb ?_ (norm_nonneg _) a.coe_nonneg)
  rw [← dist_eq_norm]
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add le_rfl (hg.dist_le_mul _ _))

theorem actual_solution {n : ℕ} (z : S × U) (w : Path n S U) :
    Solution (forward A f) (backward B g) z w ↔
      (w 0).1 = z.1 ∧ (w (Fin.last n)).2 = z.2 ∧
      ∀ i : Fin n, w i.succ = step A B f g (w i.castSucc) := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
  rw [Prod.ext_iff]
  change _ ∧ (w i.castSucc).2 = B.symm ((w i.succ).2 - g (w i.castSucc)) ↔
    _ ∧ (w i.succ).2 = B (w i.castSucc).2 + g (w i.castSucc)
  rw [B.eq_symm_apply,eq_sub_iff_add_eq,eq_comm (a := B _ + _)]
  rfl

/-- The boundary map exists and is C² for every n. Its Lipschitz constant
in the maximum norm is bounded by 1/(1-a-ε). -/
theorem passage [CompleteSpace S] [CompleteSpace U] (n : ℕ)
    (ha : ‖A‖ ≤ a) (hb : ‖(B.symm : U →L[ℝ] U)‖ ≤ a) (hk : a+ε < 1)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hdf : ∀ x, ‖fderiv ℝ f x‖ ≤ ε) (hdg : ∀ x, ‖fderiv ℝ g x‖ ≤ ε) :
    ∃ W : S × U → Path n S U, ContDiff ℝ 2 W ∧
      (∀ z w, W z = w ↔
        (w 0).1 = z.1 ∧ (w (Fin.last n)).2 = z.2 ∧
        ∀ i : Fin n, w i.succ = step A B f g (w i.castSucc)) ∧
      ∀ z t, (1-((a:ℝ)+ε)) * dist (W z) (W t) ≤ dist z t := by
  have lf : LipschitzWith ε f :=
    lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable (by norm_num)) hdf
  have lg : LipschitzWith ε g :=
    lipschitzWith_of_nnNorm_fderiv_le (hg.differentiable (by norm_num)) hdg
  have cs : ContDiff ℝ 2 (forward A f) := (A.contDiff.comp contDiff_fst).add hf
  have cu : ContDiff ℝ 2 (backward B g) :=
    B.symm.contDiff.comp (contDiff_snd.sub (hg.comp contDiff_fst))
  have ls : LipschitzWith (a+ε) (forward A f) :=
    lipschitzWith_iff_dist_le_mul.mpr (forward_bound ha lf)
  have lu : LipschitzWith (a+ε) (backward B g) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    rintro ⟨p,u⟩ ⟨q,v⟩
    apply (backward_bound hb lg p q u v).trans
    change _ ≤ ((a:ℝ)+ε) * max (dist p q) (dist u v)
    have h₁ : (a:ℝ) + ε < 1 := hk
    have h₂ : (a:ℝ) ≤ 1 := by linarith [ε.coe_nonneg]
    have h₃ : (a:ℝ) * ε ≤ ε := mul_le_of_le_one_left ε.coe_nonneg h₂
    rw [mul_add,add_mul,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) a.coe_nonneg)
      (mul_le_mul h₃ (le_max_left _ _) dist_nonneg ε.coe_nonneg)
  obtain ⟨W,hW,hsol,hlip⟩ := boundary_solve n cs cu hk ls lu
  exact ⟨W,hW,fun z w => (hsol z w).trans (actual_solution _ _),hlip⟩

#print axioms passage
end Closing.Saddle

