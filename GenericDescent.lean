module

public import GenericCount
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
/-! Section 10.1. Descent of the image and intersection spaces, then
separation of the exceptional projections. -/

open Set Matrix Module
noncomputable section
namespace Closing.Analytic.Count
variable {D E F : Type*} [Field D] [Field E] [Field F] [Algebra D E] [Algebra F E]
variable {I J L R : Type*}

def parts (π : E →ₗ[D] D) (v : L → E) : L → E :=
  fun j => algebraMap D E (π (v j))

/-- A space defined over a subfield is preserved by taking each coordinate
in any basis of the ambient field over that subfield. -/
def Descends (D : Type*) [Field D] [Algebra D E] (S : Submodule E (L → E)) : Prop :=
  ∀ (x : L → E), x ∈ S → ∀ π : E →ₗ[D] D, parts π x ∈ S

theorem Descends.inf {S T : Submodule E (L → E)} (hS : Descends D S)
    (hT : Descends D T) : Descends D (S ⊓ T) :=
  fun x h π => ⟨hS x h.1 π,hT x h.2 π⟩

theorem parts_mul [Fintype I] (A : Matrix L I E)
    (hA : ∀ j i, A j i ∈ range (algebraMap D E))
    (π : E →ₗ[D] D) (x : I → E) :
    parts π (A *ᵥ x) = A *ᵥ parts π x := by
  funext j
  change algebraMap D E (π (∑ i, A j i * x i)) = ∑ i, A j i * algebraMap D E (π (x i))
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨a,e⟩ := hA j i
  rw [← e, ← Algebra.smul_def, map_smul, smul_eq_mul, map_mul]

theorem descends_range [Fintype I] (A : Matrix L I E)
    (hA : ∀ j i, A j i ∈ range (algebraMap D E)) :
    Descends D A.mulVecLin.range := by
  rintro _ ⟨x,rfl⟩ π
  exact ⟨parts π x, (parts_mul A hA π x).symm⟩

theorem Descends.span [Fintype L] {S : Submodule E (L → E)} (hS : Descends D S) :
    Submodule.span E {x : L → E | x ∈ S ∧ ∀ j, x j ∈ range (algebraMap D E)} = S := by
  classical
  refine le_antisymm (Submodule.span_le.mpr (fun _ hx => hx.1)) ?_
  intro x hx
  let b := Free.chooseBasis D E
  let s := Finset.univ.biUnion (fun j => (b.repr (x j)).support)
  have he : ∑ i ∈ s, b i • parts (b.coord i) x = x := by
    funext j
    have hs : (b.repr (x j)).support ⊆ s :=
      Finset.subset_biUnion_of_mem (fun j => (b.repr (x j)).support) (Finset.mem_univ j)
    have h := b.linearCombination_repr (x j)
    rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ hs _
      (by intro _ _; simp)] at h
    rw [Finset.sum_apply]
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro i _
    change b i * algebraMap D E (b.coord i (x j)) = b.repr (x j) i • b i
    rw [Basis.coord_apply,Algebra.smul_def,mul_comm]
  rw [← he]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨hS x hx _,fun j => ⟨_,rfl⟩⟩

/-- Row reduction over D is legitimate even for the intersection of
images. The resulting list of columns may be padded with zero columns. -/
theorem Descends.generators [Fintype L] {S : Submodule E (L → E)} (hS : Descends D S)
    {n : ℕ} (h : finrank E S ≤ n) :
    ∃ A : Matrix L (Fin n) E, (∀ j i, A j i ∈ range (algebraMap D E)) ∧
      S ≤ A.mulVecLin.range := by
  classical
  let T := {x : L → E | x ∈ S ∧ ∀ j, x j ∈ range (algebraMap D E)}
  obtain ⟨t,hsub,he,hi⟩ := exists_linearIndependent E T
  have ht : Submodule.span E t = S := he.trans hS.span
  have := hi.finite
  let := Fintype.ofFinite t
  have hc : Fintype.card t ≤ Fintype.card (Fin n) := by
    rw [← finrank_span_eq_card hi, Subtype.range_val,ht,Fintype.card_fin]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f := Function.extend e (fun x : t => x.val) (fun _ => (0 : L → E))
  let A : Matrix L (Fin n) E := Matrix.of fun j i => f i j
  have hji (x : t) : f (e x) = x.val := e.injective.extend_apply _ _ x
  refine ⟨A,?_,?_⟩
  · intro j i
    change f i j ∈ range (algebraMap D E)
    by_cases hi : ∃ x, e x = i
    · obtain ⟨x,rfl⟩ := hi
      rw [hji]
      exact (hsub x.property).2 j
    · unfold f
      rw [Function.extend_apply' _ _ _ hi]
      exact ⟨0,map_zero _⟩
  · rw [Matrix.range_mulVecLin,← ht]
    apply Submodule.span_mono
    intro x hx
    exact ⟨e ⟨x,hx⟩,hji ⟨x,hx⟩⟩

#print axioms Descends.generators

/-- Every algebraic family of columns has the descent property over
the relative algebraic closure. -/
theorem descends_alg [Fintype I] (A : Matrix L I E)
    (hA : ∀ j i, IsAlgebraic F (A j i)) :
    Descends (algebraicClosure F E) A.mulVecLin.range :=
  descends_range A (fun j i => ⟨⟨_,mem_algebraicClosure_iff.mpr (hA j i)⟩,rfl⟩)

theorem Descends.alg_generators [Fintype L] {S : Submodule E (L → E)}
    (hS : Descends (algebraicClosure F E) S) {n : ℕ} (h : finrank E S ≤ n) :
    ∃ A : Matrix L (Fin n) E, (∀ j i, IsAlgebraic F (A j i)) ∧ S ≤ A.mulVecLin.range := by
  obtain ⟨A,hA,ht⟩ := hS.generators h
  refine ⟨A,fun j i => ?_,ht⟩
  obtain ⟨x, he⟩ := hA j i
  rw [← he]
  exact mem_algebraicClosure_iff.mp x.property

theorem kernel_on_space [Fintype J] [Fintype L] [Fintype R] {d : ℕ}
    (P : Matrix R L E)
    (hp : AlgebraicIndependent F (fun p : R × L => P p.1 p.2))
    (y : J → E) (S : Submodule E (L → E))
    (hS : Descends (algebraicClosure (IntermediateField.adjoin F (range y)) E) S)
    (hd : finrank E S ≤ d+1) (hc : Fintype.card J + d < Fintype.card R)
    (w : L → E) (hs : w ∈ S) (hk : P *ᵥ w = 0) : w = 0 := by
  obtain ⟨A,hA,ht⟩ := hS.alg_generators hd
  exact no_kernel_vector P hp y A hA hc w (ht hs) hk

theorem fixed_kernel_space [Fintype L] (P : Matrix (Fin 12) L E)
    (hp : AlgebraicIndependent F (fun p : Fin 12 × L => P p.1 p.2))
    (S : Submodule E (L → E)) (hS : Descends (algebraicClosure F E) S)
    (hd : finrank E S ≤ 12)
    (w : L → E) (hs : w ∈ S) (hk : P *ᵥ w = 0) : w = 0 := by
  obtain ⟨A,hA,ht⟩ := hS.alg_generators hd
  exact fixed_point P hp A hA w (ht hs) hk

/-- The unobserved directions form the image of the kernel of
the contact observation. -/
def unobserved [Fintype I] (A : Matrix L I E) (l : I → E) :
    Submodule E (L → E) :=
  (LinearMap.ker (dotProductBilin E E l)).map A.mulVecLin

theorem descends_unobserved [Fintype I] (A : Matrix L I E) (l : I → E)
    (hA : ∀ j i, IsAlgebraic F (A j i)) (hl : ∀ i, IsAlgebraic F (l i)) :
    Descends (algebraicClosure F E) (unobserved A l) := by
  let D := algebraicClosure F E
  rintro _ ⟨x,hx,rfl⟩ π
  refine ⟨parts π x,?_,(parts_mul A (fun j i => ⟨⟨_,mem_algebraicClosure_iff.mpr (hA j i)⟩,rfl⟩)
    π x).symm⟩
  let B : Matrix Unit I E := Matrix.of fun _ => l
  have he := congrFun (parts_mul B (fun _ i => ⟨⟨_,mem_algebraicClosure_iff.mpr (hl i)⟩,rfl⟩)
    π x) ()
  change algebraMap D E (π (l ⬝ᵥ x)) = l ⬝ᵥ parts π x at he
  change l ⬝ᵥ x = 0 at hx
  change l ⬝ᵥ parts π x = 0
  rw [← he,hx,map_zero,map_zero]

theorem unobserved_small [Fintype I] [Fintype L] (A : Matrix L I E) (l : I → E)
    (hi : Function.Injective A.mulVec) (hl : l ≠ 0) :
    finrank E (unobserved A l) < Fintype.card I := by
  classical
  have ht : unobserved A l < A.mulVecLin.range := by
    apply lt_of_le_not_ge
    · rintro _ ⟨x,_,rfl⟩
      exact ⟨x,rfl⟩
    intro h
    apply hl
    funext i
    let x : I → E := Pi.single i 1
    obtain ⟨y,hy,he⟩ := h (show A.mulVecLin x ∈ A.mulVecLin.range from ⟨x,rfl⟩)
    have hxy : y = x := hi he
    change l ⬝ᵥ y = 0 at hy
    rw [hxy] at hy
    simpa [dotProduct,x,Pi.single_apply] using hy
  have h := Submodule.finrank_lt_finrank_of_lt ht
  rw [LinearMap.finrank_range_of_inj (show Function.Injective A.mulVecLin from hi),
      finrank_pi] at h
  exact h

#print axioms descends_unobserved
#print axioms unobserved_small

theorem intersection_small [Fintype L] {S T : Submodule E (L → E)}
    (hs : finrank E S ≤ 12) (ht : finrank E T ≤ 12) (hne : S ≠ T) :
    finrank E (S ⊓ T : Submodule E (L → E)) ≤ 11 := by
  by_contra! h
  apply hne
  have he : S ⊓ T = S :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left
      ((Submodule.finrank_mono inf_le_left).antisymm (by omega))
  have he' : S ⊓ T = T :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right
      ((Submodule.finrank_mono inf_le_right).antisymm (by omega))
  exact he.symm.trans he'

/-- Two distinct image spaces of dimension at most 12, defined
algebraically over a single parameter, cannot both meet ker P nontrivially.
No basis for their intersection has to be supplied. -/
theorem separate_spaces [Fintype L] (P : Matrix (Fin 12) L E)
    (hp : AlgebraicIndependent F (fun p : Fin 12 × L => P p.1 p.2))
    (y : Fin 1 → E) (S T : Submodule E (L → E))
    (hS : Descends (algebraicClosure (IntermediateField.adjoin F (range y)) E) S)
    (hT : Descends (algebraicClosure (IntermediateField.adjoin F (range y)) E) T)
    (hs : finrank E S ≤ 12) (ht : finrank E T ≤ 12) (hne : S ≠ T)
    (w z : L → E) (hw : w ∈ S) (hz : z ∈ T)
    (hkw : P *ᵥ w = 0) (hkz : P *ᵥ z = 0) : w = 0 ∨ z = 0 := by
  by_cases hw0 : w = 0
  · exact Or.inl hw0
  right
  obtain ⟨A,hA,hsa⟩ := hS.alg_generators hs
  obtain ⟨B,hB,htb⟩ := hT.alg_generators ht
  let W : Matrix L (Fin 2) E := Matrix.of (fun j k => (![w,z] : Fin 2 → L → E) k j)
  have ha (k j i) : IsAlgebraic (IntermediateField.adjoin F (range y))
      ((![A,B] : Fin 2 → Matrix L (Fin 12) E) k j i) := by
    fin_cases k
    · exact hA j i
    · exact hB j i
  have hm (k : Fin 2) : W.col k ∈
      ((![A,B] : Fin 2 → Matrix L (Fin 12) E) k).mulVecLin.range := by
    fin_cases k
    · exact hsa hw
    · exact htb hz
  have hk : P * W = 0 := by
    ext r k
    fin_cases k
    · exact congrFun hkw r
    · exact congrFun hkz r
  have hh := two_lines P hp y ![A,B] ha W hm hk
  have he : ¬ (∀ a : E, a • w ≠ z) := fun h => hh ((LinearIndependent.pair_iff' hw0).mpr h)
  obtain ⟨a,ea⟩ := not_forall.mp he
  have he' : a • w = z := not_not.mp ea
  have hc : z ∈ S ⊓ T := ⟨he' ▸ S.smul_mem a hw,hz⟩
  exact kernel_on_space (d:=10) P hp y _ (hS.inf hT) (intersection_small hs ht hne)
    (by simp) z hc hkz

theorem singular_vector [Fintype I] (A : Matrix L I E) (h : ¬ Function.Injective A.mulVec) :
    ∃ u, u ≠ 0 ∧ A *ᵥ u = 0 := by
  rw [Function.Injective] at h
  push Not at h
  obtain ⟨u,v,e,hne⟩ := h
  exact ⟨u-v,sub_ne_zero.mpr hne,by rw [mulVec_sub,e,sub_self]⟩

theorem projected_obs [Fintype I] [Fintype L] (hI : Fintype.card I = 12)
    (P : Matrix (Fin 12) L E)
    (hp : AlgebraicIndependent F (fun p : Fin 12 × L => P p.1 p.2))
    (y : Fin 1 → E) (A : Matrix L I E) (l : I → E)
    (ha : ∀ j i, IsAlgebraic (IntermediateField.adjoin F (range y)) (A j i))
    (hl : ∀ i, IsAlgebraic (IntermediateField.adjoin F (range y)) (l i))
    (hi : Function.Injective A.mulVec) (hn : l ≠ 0)
    (x : I → E) (hk : (P * A) *ᵥ x = 0) (hx : l ⬝ᵥ x = 0) : x = 0 := by
  have hr := unobserved_small A l hi hn
  rw [hI] at hr
  apply hi
  rw [mulVec_zero]
  rw [← mulVec_mulVec] at hk
  exact kernel_on_space (d:=10) P hp y _ (descends_unobserved A l ha hl)
    (by omega) (by simp) _ ⟨x,hx,rfl⟩ hk

theorem projected_sep [Fintype I] [Fintype L] (hI : Fintype.card I = 12)
    (P : Matrix (Fin 12) L E)
    (hp : AlgebraicIndependent F (fun p : Fin 12 × L => P p.1 p.2))
    (y : Fin 1 → E) (A B : Matrix L I E)
    (ha : ∀ j i, IsAlgebraic (IntermediateField.adjoin F (range y)) (A j i))
    (hb : ∀ j i, IsAlgebraic (IntermediateField.adjoin F (range y)) (B j i))
    (hi : Function.Injective A.mulVec) (hj : Function.Injective B.mulVec)
    (hne : A.mulVecLin.range = B.mulVecLin.range → ∀ j i, IsAlgebraic F (A j i)) :
    Function.Injective (P * A).mulVec ∨ Function.Injective (P * B).mulVec := by
  by_contra! h
  obtain ⟨u,hu,hu0⟩ := singular_vector (P * A) h.1
  obtain ⟨v,hv,hv0⟩ := singular_vector (P * B) h.2
  rw [← mulVec_mulVec] at hu0 hv0
  have hr : finrank E A.mulVecLin.range ≤ 12 := by
    rw [LinearMap.finrank_range_of_inj (show Function.Injective A.mulVecLin from hi),
      finrank_pi,hI]
  have hs : finrank E B.mulVecLin.range ≤ 12 := by
    rw [LinearMap.finrank_range_of_inj (show Function.Injective B.mulVecLin from hj),
      finrank_pi,hI]
  have hx : A *ᵥ u ≠ 0 := fun hh => hu (hi (by rw [hh,mulVec_zero]))
  have hy : B *ᵥ v ≠ 0 := fun hh => hv (hj (by rw [hh,mulVec_zero]))
  by_cases he : A.mulVecLin.range = B.mulVecLin.range
  · exact hx (fixed_kernel_space P hp _ (descends_alg A (hne he)) hr _
      ⟨u,rfl⟩ hu0)
  exact hy ((separate_spaces P hp y _ _ (descends_alg A ha) (descends_alg B hb)
    hr hs he _ _ ⟨u,rfl⟩ ⟨v,rfl⟩ hu0 hv0).resolve_left hx)

#print axioms separate_spaces
#print axioms projected_obs
#print axioms projected_sep
end Closing.Analytic.Count
end
