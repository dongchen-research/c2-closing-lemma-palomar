module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Max

@[expose] public section
/-! Change from a triangular system in an orthonormal frame to a basis in
the original coordinates. The last nonzero coordinate detects a nonzero
linear combination of the columns. -/

noncomputable section
namespace Closing.MET
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ}

private theorem sum_columns (v : Fin d → W) (D : W →ₗ[ℝ] V)
    (E : Fin d → V) (Q : Fin d → Fin d → ℝ)
    (h : ∀ j, D (v j) = ∑ i, Q i j • E i) (c : Fin d → ℝ) :
    D (∑ j, c j • v j) = ∑ i, (∑ j, c j * Q i j) • E i := by
  simp only [map_sum,map_smul,h,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem sum_basis (b : Module.Basis (Fin d) ℝ W) (D : W →ₗ[ℝ] V)
    (E : Fin d → V) (Q : Fin d → Fin d → ℝ)
    (h : ∀ j, D (b j) = ∑ i, Q i j • E i) (v : W) :
    D v = ∑ i, (∑ j, b.repr v j * Q i j) • E i := by
  simpa only [b.sum_repr] using sum_columns b D E Q h (b.repr v)

private theorem columns_independent (v : Fin d → W) (D : W →ₗ[ℝ] V)
    (E : Fin d → V) (Q : Fin d → Fin d → ℝ)
    (h : ∀ j, D (v j) = ∑ i, Q i j • E i) (hE : Orthonormal ℝ E)
    (hQ : ∀ i j, j < i → Q i j = 0) (hp : ∀ i, 0 < Q i i) :
    LinearIndependent ℝ v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc k
  have hzero : ∑ i, (∑ j, c j * Q i j) • E i = 0 := by
    rw [←sum_columns v D E Q h c, hc, map_zero]
  by_contra hk
  let S := Finset.univ.filter fun i => c i ≠ 0
  have hne : S.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  let i := S.max' hne
  have hi : c i ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hne)).2
  have hz := Fintype.linearIndependent_iff.mp hE.linearIndependent
    (fun i => ∑ j, c j * Q i j) hzero i
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hz
  · exact mul_ne_zero hi (hp i).ne' hz
  · intro j hj hji
    by_cases h' : c j = 0
    · rw [h',zero_mul]
    · have hle : j ≤ i := S.le_max' j (Finset.mem_filter.mpr ⟨hj,h'⟩)
      rw [hQ i j (lt_of_le_of_ne hle hji),mul_zero]

variable [FiniteDimensional ℝ W] [NeZero d]

theorem pull_basis (T : Submodule ℝ V) (E : Fin d → V) (Q : Fin d → Fin d → ℝ)
    (D : W →ₗ[ℝ] V) (hE : Orthonormal ℝ E) (ht : ∀ i, E i ∈ T)
    (hQ : ∀ i j, j < i → Q i j = 0) (hp : ∀ i, 0 < Q i i)
    (hw : Module.finrank ℝ W = d) (hT : Module.finrank ℝ T = d)
    (hi : Function.Injective D) (hm : ∀ v, D v ∈ T) :
    ∃ b : Module.Basis (Fin d) ℝ W, ∀ j, D (b j) = ∑ i, Q i j • E i := by
  have : FiniteDimensional ℝ T := .of_finrank_pos (by rw [hT]; exact NeZero.pos d)
  let L := LinearMap.codRestrict T D hm
  have hL : Function.Injective L := fun _ _ h => hi (congrArg Subtype.val h)
  have onto : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hw.trans hT.symm)).mp hL
  have pre (j : Fin d) : ∃ w, D w = ∑ i, Q i j • E i := by
    have hu : ∑ i, Q i j • E i ∈ T :=
      T.sum_mem fun i _ => T.smul_mem _ (ht i)
    obtain ⟨w,hw'⟩ := onto ⟨_,hu⟩
    exact ⟨w,congrArg Subtype.val hw'⟩
  choose v hv using pre
  have hli := columns_independent v D E Q hv hE hQ hp
  have hcard : Fintype.card (Fin d) = Module.finrank ℝ W := (Fintype.card_fin d).trans hw.symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hli hcard,?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact hv

#print axioms pull_basis
#print axioms sum_basis
end Closing.MET
