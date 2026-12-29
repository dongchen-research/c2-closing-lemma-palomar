module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

@[expose] public section
/-! Continuity, triangularity and inversion for moving orthonormal frames. -/

noncomputable section
open Set Submodule InnerProductSpace
namespace Closing.MET.QR

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}
abbrev Q (u : Fin d → V) := gramSchmidtNormed ℝ u
abbrev prior (u : Fin d → V) (i : Fin d) := span ℝ (u '' Set.Iio i)

theorem prior_eq (u : Fin d → V) (i : Fin d) : prior (Q u) i = prior u i :=
  (span_gramSchmidtNormed u _).trans (span_gramSchmidt_Iio ℝ u i)

theorem range_eq (u : Fin d → V) :
    span ℝ (range (Q u)) = span ℝ (range u) :=
  (span_gramSchmidtNormed_range u).trans (span_gramSchmidt ℝ u)

theorem perp {u : Fin d → V} (hu : Orthonormal ℝ u) (i : Fin d) :
    u i ∈ (prior u i)ᗮ := by
  apply (mem_orthogonal _ _).mpr
  have h : prior u i ≤ (ℝ ∙ u i)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact mem_orthogonal_singleton_iff_inner_left.mpr (hu.inner_eq_zero (show j < i from hj).ne)
  exact fun _ hv => mem_orthogonal_singleton_iff_inner_left.mp (h hv)

theorem leading {u : Fin d → V} (hu : LinearIndependent ℝ u) (i : Fin d) :
    ∃ c : ℝ, 0 < c ∧ u i - c • Q u i ∈ prior u i := by
  have h := norm_pos_iff.mpr (gramSchmidt_ne_zero i hu)
  refine ⟨‖gramSchmidt ℝ u i‖,h,?_⟩
  have hc : ‖gramSchmidt ℝ u i‖ • Q u i = gramSchmidt ℝ u i :=
    smul_inv_smul₀ h.ne' _
  rw [hc]
  unfold prior
  rw [← span_gramSchmidt_Iio ℝ u i]
  rw [gramSchmidt_def'' ℝ u i]
  rw [add_sub_cancel_left]
  exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (subset_span
    (Set.mem_image_of_mem _ (show j ∈ Set.Iio i from Finset.mem_Iio.mp hj)))

theorem diagonal_pos {u : Fin d → V} (hu : LinearIndependent ℝ u) (i : Fin d) :
    0 < inner ℝ (Q u i) (u i) := by
  obtain ⟨c,hc,he⟩ := leading hu i
  rw [← prior_eq] at he
  have ho : Orthonormal ℝ (Q u) := gramSchmidtNormed_orthonormal hu
  have h := (mem_orthogonal' _ _).mp (perp ho i) _ he
  rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,ho.norm_eq_one,
    one_pow, mul_one,sub_eq_zero] at h
  exact h.symm ▸ hc

theorem triangular (u : Fin d → V) (i j : Fin d) (hj : j < i) :
    inner ℝ (Q u i) (u j) = 0 := by
  unfold Q gramSchmidtNormed
  rw [inner_smul_left,gramSchmidt_inv_triangular ℝ u hj,mul_zero]

theorem expand {u : Fin d → V} (hu : LinearIndependent ℝ u) (j : Fin d) :
    u j = ∑ i, inner ℝ (Q u i) (u j) • Q u i := by
  have h : u j ∈ span ℝ (range (Q u)) := by rw [range_eq]; exact subset_span (mem_range_self _)
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp h
  have ho : Orthonormal ℝ (Q u) := gramSchmidtNormed_orthonormal hu
  have hi (i : Fin d) : inner ℝ (Q u i) (u j) = c i := by
    conv_lhs => rhs; rw [← hc]
    exact ho.inner_right_fintype c i
  simp_rw [hi]
  exact hc.symm

/-- The positive normalization fixes signs, so lifting a linear map
and then lifting its inverse recovers the initial frame. -/
theorem back {u w : Fin d → V} (hu : Orthonormal ℝ u) (hw : LinearIndependent ℝ w)
    (b : V →ₗ[ℝ] V) (hb : ∀ i, b (w i) = u i)
    (hli : LinearIndependent ℝ (b ∘ Q w)) :
    Q (b ∘ Q w) = u := by
  let z := b ∘ Q w
  have he : b ∘ w = u := funext hb
  have hm (i : Fin d) : (prior w i).map b = prior u i := by
    unfold prior
    rw [Submodule.map_span,← Set.image_comp,he]
  funext i
  have hp : prior z i = prior u i := by
    change span ℝ ((b ∘ Q w) '' Set.Iio i) = _
    rw [Set.image_comp,← Submodule.map_span]
    exact (congrArg (Submodule.map b) (prior_eq w i)).trans (hm i)
  obtain ⟨c,hc,hw'⟩ := leading hw i
  obtain ⟨e,hε,hz⟩ := leading hli i
  have h1 : u i - c • z i ∈ prior u i := by
    have h := Submodule.mem_map_of_mem (f := b) hw'
    rw [hm i,map_sub,map_smul,hb] at h
    exact h
  have h2 : z i - e • Q z i ∈ prior u i := hp ▸ hz
  have h3 : u i - (c*e) • Q z i ∈ prior u i := by
    have h := (prior u i).add_mem h1 ((prior u i).smul_mem c h2)
    rwa [smul_sub,sub_add_sub_cancel,← mul_smul] at h
  have h4 : Q z i ∈ (prior u i)ᗮ := by
    rw [← hp,← prior_eq z i]
    exact perp (gramSchmidtNormed_orthonormal hli) i
  have h5 := (prior u i)ᗮ.sub_mem (perp hu i) ((prior u i)ᗮ.smul_mem (c*e) h4)
  have h6 := sub_eq_zero.mp (Submodule.disjoint_def.mp (prior u i).orthogonal_disjoint _ h3 h5)
  have h7 := congrArg norm h6
  have h8 : Orthonormal ℝ (Q z) := gramSchmidtNormed_orthonormal hli
  rw [hu.norm_eq_one,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hc hε),
    h8.norm_eq_one,mul_one] at h7
  rw [← h7,one_smul] at h6
  exact h6.symm

theorem continuous_frame {Y : Type} [TopologicalSpace Y] {u : Y → Fin d → V}
    (hu : Continuous u) (h : ∀ y, LinearIndependent ℝ (u y)) :
    Continuous (fun y => Q (u y)) := by
  have h0 (i : Fin d) (y : Y) : ‖gramSchmidt ℝ (u y) i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (h y))
  have h1 (i : Fin d) : Continuous (fun y => gramSchmidt ℝ (u y) i) := by
    apply wellFounded_lt.induction i
    intro i ih
    have hi := (continuous_apply i).comp hu
    have he (y : Y) : gramSchmidt ℝ (u y) i = u y i - ∑ j ∈ Finset.Iio i,
        (inner ℝ (gramSchmidt ℝ (u y) j) (u y i) / ‖gramSchmidt ℝ (u y) j‖ ^ 2) •
        gramSchmidt ℝ (u y) j := by
      rw [eq_sub_iff_add_eq]
      exact (gramSchmidt_def'' ℝ (u y) i).symm
    simp_rw [he]
    apply hi.sub
    apply continuous_finsetSum
    intro j hj
    have h' := ih j (Finset.mem_Iio.mp hj)
    exact ((h'.inner hi).div₀ (h'.norm.pow 2) (fun y => pow_ne_zero 2 (h0 j y))).smul h'
  exact continuous_pi fun i => ((h1 i).norm.inv₀ (h0 i)).smul (h1 i)

end Closing.MET.QR
