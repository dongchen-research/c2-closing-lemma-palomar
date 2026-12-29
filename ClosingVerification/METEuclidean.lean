module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

@[expose] public section
/-! Change of coordinates in the ambient normed space. This transfers
the closed family of subspaces and the linear cocycle together. -/
noncomputable section
namespace Closing.MET
variable {X U V : Type} [MetricSpace X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

def pushT (L : U ≃L[ℝ] V) (T : X → Submodule ℝ U) (x : X) : Submodule ℝ V :=
  (T x).comap L.symm.toLinearEquiv.toLinearMap

def pushA (L : U ≃L[ℝ] V) (A : X → U →L[ℝ] U) (x : X) : V →L[ℝ] V :=
  L.toContinuousLinearMap.comp ((A x).comp L.symm.toContinuousLinearMap)

theorem transport (L : U ≃L[ℝ] V) (f : X ≃ₜ X) (T : X → Submodule ℝ U)
    (A : X → U →L[ℝ] U) (hc : Continuous A)
    (hclosed : IsClosed {p : X × U | p.2 ∈ T p.1})
    (hd : ∀ x, Module.finrank ℝ (T x) = d)
    (hinj : ∀ x, Set.InjOn (A x) (T x))
    (hmap : ∀ x, ∀ v ∈ T x, A x v ∈ T (f x)) :
    Continuous (pushA L A) ∧ IsClosed {p : X × V | p.2 ∈ pushT L T p.1} ∧
      (∀ x, Module.finrank ℝ (pushT L T x) = d) ∧
      (∀ x, Set.InjOn (pushA L A x) (pushT L T x)) ∧
      (∀ x, ∀ v ∈ pushT L T x, pushA L A x v ∈ pushT L T (f x)) := by
  refine ⟨?_,?_,fun x => ?_,fun x => ?_,fun x v hv => ?_⟩
  · exact (continuous_const (y := L.toContinuousLinearMap)).clm_comp
      (hc.clm_comp (continuous_const (y := L.symm.toContinuousLinearMap)))
  · exact hclosed.preimage (f := fun p : X × V => (p.1,L.symm p.2))
      (continuous_fst.prodMk (L.symm.continuous.comp continuous_snd))
  · unfold pushT
    rw [Submodule.comap_equiv_eq_map_symm]
    exact (L.symm.toLinearEquiv.symm.submoduleMap (T x)).finrank_eq.symm.trans (hd x)
  · intro v hv w hw he
    change L (A x (L.symm v)) = L (A x (L.symm w)) at he
    exact L.symm.injective (hinj x hv hw (L.injective he))
  · change L.symm (L (A x (L.symm v))) ∈ T (f x)
    rw [L.symm_apply_apply]
    exact hmap x _ hv

theorem norm_compare (L : U ≃L[ℝ] V) :
    ∃ C : ℝ, 0 < C ∧ (∀ v, ‖L v‖ ≤ C * ‖v‖) ∧ (∀ v, ‖v‖ ≤ C * ‖L v‖) := by
  let M := max ‖L.toContinuousLinearMap‖ ‖L.symm.toContinuousLinearMap‖
  refine ⟨max 1 M,one_pos.trans_le (le_max_left _ _),fun v => ?_,fun v => ?_⟩
  · exact (L.toContinuousLinearMap.le_opNorm v).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · have he : ‖L.symm (L v)‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L v‖ :=
      L.symm.toContinuousLinearMap.le_opNorm (L v)
    rw [L.symm_apply_apply] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))

#print axioms transport
#print axioms norm_compare
end Closing.MET
