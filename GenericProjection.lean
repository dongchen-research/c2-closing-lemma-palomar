module

public import GenericDescent
public import Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
/-! Section 10.1. Pairwise separation and injectivity of the stacked
system on an affine parameter line. The unprojected polynomial blocks
already have the tangent removed. -/

open Set Matrix Module Polynomial
noncomputable section
namespace Closing.Analytic.Count
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable {I L D : Type*} [Fintype I] [Fintype L]

/-- A rectangular polynomial matrix with independent columns at one
F-valued specialization remains injective at a transcendental point.
The determinant is used only symbolically, with value 1 at the witness. -/
theorem injective_at_transcendental (A : Matrix L I F[X]) (s : F)
    (h : Function.Injective (A.map (evalRingHom s)).mulVec)
    {t : E} (ht : Transcendental F t) :
    Function.Injective (A.map (aeval t)).mulVec := by
  classical
  let B := A.map (evalRingHom s)
  have he : LinearMap.ker B.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr h
  obtain ⟨T,hT⟩ := LinearMap.exists_leftInverse_of_injective _ he
  let U := LinearMap.toMatrix' T
  have hu : U * B = 1 := by
    simpa only [LinearMap.toMatrix'_comp,Matrix.toMatrix'_mulVecLin,
      LinearMap.toMatrix'_id] using congrArg LinearMap.toMatrix' hT
  let V : Matrix I L F[X] := U.map C
  have hv : V.map (evalRingHom s) = U := by ext; simp [V]
  have hone : evalRingHom s (V * A).det = 1 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hv,hu,det_one]
  have hn : (V * A).det ≠ 0 := fun e => one_ne_zero (by rw [← hone,e,map_zero])
  have hne : (aeval t : F[X] →ₐ[F] E).toRingHom (V * A).det ≠ 0 := by
    intro hzero
    exact ht ⟨_,hn,hzero⟩
  rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul] at hne
  have hi := mulVec_injective_iff.mpr (linearIndependent_cols_of_det_ne_zero hne)
  intro u v e
  apply hi
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact congrArg (fun x => (V.map (aeval t)) *ᵥ x) e

/-- If the images differ at a known specialization s in F then a
coincidence of the image spaces forces the parameter to be algebraic. -/
theorem coincidence_algebraic (A B : Matrix L I F[X]) (s : F)
    (ha : Function.Injective (A.map (evalRingHom s)).mulVec)
    (hb : Function.Injective (B.map (evalRingHom s)).mulVec)
    (hsep : (A.map (evalRingHom s)).mulVecLin.range ≠ (B.map (evalRingHom s)).mulVecLin.range)
    (t : E) (h : (A.map (aeval t)).mulVecLin.range = (B.map (aeval t)).mulVecLin.range) :
    IsAlgebraic F t := by
  by_contra ht
  have hle : ¬ (B.map (evalRingHom s)).mulVecLin.range ≤
      (A.map (evalRingHom s)).mulVecLin.range := by
    intro hsub
    apply hsep
    symm
    apply Submodule.eq_of_le_of_finrank_eq hsub
    rw [LinearMap.finrank_range_of_inj
          (show Function.Injective (A.map (evalRingHom s)).mulVecLin from ha),
        LinearMap.finrank_range_of_inj
          (show Function.Injective (B.map (evalRingHom s)).mulVecLin from hb)]
  rw [range_mulVecLin,range_mulVecLin,Submodule.span_le] at hle
  obtain ⟨w,⟨i,rfl⟩,hi⟩ := Set.not_subset.mp hle
  let C : Matrix L (Option I) F[X] := Matrix.of fun j k =>
    match k with
    | none => B j i
    | some l => A j l
  have he : Function.Injective (C.map (evalRingHom s)).mulVec :=
    Matrix.mulVec_injective_iff.mpr (linearIndependent_option.mpr
      ⟨Matrix.mulVec_injective_iff.mp ha,hi⟩)
  have he' := Matrix.mulVec_injective_iff.mp (injective_at_transcendental C s he
    (show Transcendental F t from ht))
  have hn := (linearIndependent_option.mp he').2
  apply hn
  change (B.map (aeval t)).col i ∈ Submodule.span E (range (A.map (aeval t)).col)
  rw [← range_mulVecLin,h,range_mulVecLin]
  exact Submodule.subset_span (mem_range_self i)

omit [Fintype I] [Fintype L] in
theorem alg_eval (p : F[X]) {t : E} (ht : IsAlgebraic F t) :
    IsAlgebraic F (aeval t p) := by
  let u : algebraicClosure F E := ⟨t,mem_algebraicClosure_iff.mpr ht⟩
  let f := (algebraicClosure F E).val
  change IsAlgebraic F (aeval (f u) p)
  rw [aeval_algHom_apply]
  exact mem_algebraicClosure_iff.mp (aeval u p).property

omit [Fintype I] [Fintype L] in
theorem alg_eval_param (p : F[X]) (t : E) :
    IsAlgebraic (IntermediateField.adjoin F (range (fun _ : Fin 1 => t))) (aeval t p) := by
  let T := IntermediateField.adjoin F (range (fun _ : Fin 1 => t))
  let u : T := ⟨t,IntermediateField.subset_adjoin F _ ⟨0,rfl⟩⟩
  change IsAlgebraic T (aeval (T.val u) p)
  rw [aeval_algHom_apply]
  exact isAlgebraic_algebraMap (aeval u p)

#print axioms coincidence_algebraic
#print axioms alg_eval_param

/-- The separation hypothesis needed by stack_injective at all finite t.
At s = 1 the conic direction is [1:0:1]. -/
theorem separation_parameter (hI : Fintype.card I = 12)
    (P : Matrix (Fin 12) L E)
    (hp : AlgebraicIndependent F (fun p : Fin 12 × L => P p.1 p.2))
    (A B : Matrix L I F[X]) (s : F)
    (ha : Function.Injective (A.map (evalRingHom s)).mulVec)
    (hb : Function.Injective (B.map (evalRingHom s)).mulVec)
    (hsep : (A.map (evalRingHom s)).mulVecLin.range ≠ (B.map (evalRingHom s)).mulVecLin.range)
    (t : E) (hi : Function.Injective (A.map (aeval t)).mulVec)
    (hj : Function.Injective (B.map (aeval t)).mulVec) :
    Function.Injective (P * (A.map (aeval t))).mulVec ∨
    Function.Injective (P * (B.map (aeval t))).mulVec := by
  exact projected_sep hI P hp (fun _ => t) _ _
    (fun j i => alg_eval_param (A j i) t) (fun j i => alg_eval_param (B j i) t)
    hi hj (fun eq j i => alg_eval (A j i) (coincidence_algebraic A B s ha hb hsep t eq))

/-- The observation row can be multiplied by an arbitrary nonzero weight. -/
theorem observation_parameter (hI : Fintype.card I = 12)
    (P : Matrix (Fin 12) L E)
    (hp : AlgebraicIndependent F (fun p : Fin 12 × L => P p.1 p.2))
    (A : Matrix L I F[X]) (l : I → F) (hn : l ≠ 0) (t w : E) (hw : w ≠ 0)
    (hi : Function.Injective (A.map (aeval t)).mulVec)
    (x : I → E) (hk : (P * A.map (aeval t)) *ᵥ x = 0)
    (hx : (fun i => w * algebraMap F E (l i)) ⬝ᵥ x = 0) : x = 0 := by
  let l' := fun i => algebraMap F E (l i)
  have hne : l' ≠ 0 := by
    intro h
    apply hn
    funext i
    exact (algebraMap F E).injective ((congrFun h i).trans (map_zero _).symm)
  change (w • l') ⬝ᵥ x = 0 at hx
  rw [smul_dotProduct,smul_eq_mul] at hx
  exact projected_obs hI P hp (fun _ => t) _ l' (fun j i => alg_eval_param (A j i) t)
    (fun i => (isAlgebraic_algebraMap (A:=E) (l i)).tower_top _) hi hne x hk
    ((mul_eq_zero.mp hx).resolve_left hw)

/-- The projected block at infinity is injective provided its unprojected
matrix over F has independent columns after scalar extension. -/
theorem at_infinity (hI : Fintype.card I = 12)
    (P : Matrix (Fin 12) L E)
    (hp : AlgebraicIndependent F (fun p : Fin 12 × L => P p.1 p.2))
    (A : Matrix L I F)
    (hi : Function.Injective (A.map (algebraMap F E)).mulVec) :
    Function.Injective (P * A.map (algebraMap F E)).mulVec := by
  let B := A.map (algebraMap F E)
  have ha : ∀ j i, IsAlgebraic F (B j i) := fun j i => isAlgebraic_algebraMap (A j i)
  have hr : finrank E B.mulVecLin.range ≤ 12 := by
    rw [LinearMap.finrank_range_of_inj (show Function.Injective B.mulVecLin from hi),
      finrank_pi,hI]
  intro x y h
  apply sub_eq_zero.mp
  apply hi
  rw [mulVec_zero]
  apply fixed_kernel_space P hp _ (descends_alg B ha) hr _ ⟨x-y,rfl⟩
  change (P * B) *ᵥ x = (P * B) *ᵥ y at h
  rw [Matrix.mulVecLin_apply,mulVec_mulVec,mulVec_sub,h,sub_self]

#print axioms separation_parameter
#print axioms observation_parameter
#print axioms at_infinity
end Closing.Analytic.Count
end
