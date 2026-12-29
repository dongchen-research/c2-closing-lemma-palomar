module

public import ClosingVerification.METFrameQR

@[expose] public section
/-! A compact orthonormal frame extension for a continuous bundle map.
The inverse linear map is needed only on individual fibres. Compactness
then gives continuity of the inverse map on the total frame space. -/

noncomputable section
open Set Submodule InnerProductSpace Function
namespace Closing.MET

variable {X V : Type} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ}

namespace QR

def frames (d : ℕ) (T : X → Submodule ℝ V) : Set (X × (Fin d → V)) :=
  {p | Orthonormal ℝ p.2 ∧ ∀ i, p.2 i ∈ T p.1}

theorem compact_frames {T : X → Submodule ℝ V}
    (hclosed : IsClosed {p : X × V | p.2 ∈ T p.1}) : IsCompact (frames d T) := by
  have hs : IsCompact {u : Fin d → V | ∀ i, u i ∈ Metric.sphere 0 1} :=
    isCompact_pi_infinite (s := fun _ : Fin d => Metric.sphere (0 : V) 1)
      (fun _ => isCompact_sphere _ _)
  have he (i : Fin d) : Continuous (fun p : X × (Fin d → V) => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  refine ((isCompact_univ (X := X)).prod hs).of_isClosed_subset ?_
    (fun p hp => ⟨mem_univ _,fun i => mem_sphere_zero_iff_norm.mpr (hp.1.norm_eq_one i)⟩)
  simp only [frames, orthonormal_iff_ite, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter (fun i => isClosed_iInter fun j =>
    isClosed_eq ((he i).inner (he j)) continuous_const)).inter
      (isClosed_iInter fun i => hclosed.preimage (continuous_fst.prodMk (he i)))

omit [MetricSpace X] [CompactSpace X] in
theorem frame_onto {T : X → Submodule ℝ V} (hd : ∀ x, Module.finrank ℝ (T x) = d) :
    Surjective (fun y : ↥(frames d T) => y.val.1) := by
  intro x
  let b := (stdOrthonormalBasis ℝ (T x)).reindex (finCongr (hd x))
  exact ⟨⟨(x,(T x).subtypeₗᵢ ∘ b),
    (T x).subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal,
    fun i => (b i).property⟩,rfl⟩

omit [FiniteDimensional ℝ V] in
theorem transport {S : Submodule ℝ V} {u : Fin d → V} (a : V →ₗ[ℝ] V)
    (ha : Set.InjOn a S) (ho : Orthonormal ℝ u) (ht : ∀ i, u i ∈ S) :
    LinearIndependent ℝ (a ∘ u) :=
  ho.linearIndependent.map_injOn a (ha.mono (show span ℝ (range u) ≤ S from
    span_le.mpr (Set.range_subset_iff.mpr ht)))

omit [FiniteDimensional ℝ V] in
theorem inside {S : Submodule ℝ V} {u : Fin d → V}
    (ht : ∀ i, u i ∈ S) (i : Fin d) : Q u i ∈ S := by
  have h : span ℝ (range (Q u)) ≤ S := by
    rw [range_eq]
    exact span_le.mpr (Set.range_subset_iff.mpr ht)
  exact h (subset_span (Set.mem_range_self i))

theorem inverse_map {S T : Submodule ℝ V} (h : Module.finrank ℝ S = Module.finrank ℝ T)
    (a : V →ₗ[ℝ] V) (hi : Set.InjOn a S) (hm : ∀ v ∈ S, a v ∈ T) :
    ∃ b : V →ₗ[ℝ] V, (∀ v, b v ∈ S) ∧ Set.InjOn b T ∧
      (∀ v ∈ S, b (a v) = v) ∧ (∀ v ∈ T, a (b v) = v) := by
  have h0 : Injective (a.domRestrict S) := fun x y he => Subtype.ext (hi x.2 y.2 he)
  obtain ⟨b,hb⟩ := (a.domRestrict S).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h0)
  have h1 : Injective (a.restrict hm) := fun x y he => h0 (congrArg Subtype.val he)
  have h2 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp h1
  have h3 (v : V) (hv : v ∈ S) : (b (a v) : V) = v :=
    congrArg Subtype.val (LinearMap.congr_fun hb ⟨v,hv⟩)
  have h4 (v : V) (hv : v ∈ T) : a (b v) = v := by
    obtain ⟨w,hw⟩ := h2 ⟨v,hv⟩
    have he : a w = v := congrArg Subtype.val hw
    rw [← he,h3 _ w.2]
  refine ⟨S.subtype.comp b,fun v => (b v).2,?_,h3,h4⟩
  intro x hx y hy he
  exact (h4 x hx).symm.trans ((congrArg a he).trans (h4 y hy))

theorem fibre_bijective {S T : Submodule ℝ V}
    (h : Module.finrank ℝ S = Module.finrank ℝ T)
    (a : V →ₗ[ℝ] V) (hi : Set.InjOn a S) (hm : ∀ v ∈ S, a v ∈ T) :
    ∃ b : V →ₗ[ℝ] V,
      (∀ u : Fin d → V, Orthonormal ℝ u → (∀ i, u i ∈ S) → Q (b ∘ Q (a ∘ u)) = u) ∧
      (∀ w : Fin d → V, Orthonormal ℝ w → (∀ i, w i ∈ T) →
        Orthonormal ℝ (Q (b ∘ w)) ∧ (∀ i, Q (b ∘ w) i ∈ S) ∧ Q (a ∘ Q (b ∘ w)) = w) := by
  obtain ⟨b,hs,hb,h₁,h₂⟩ := inverse_map h a hi hm
  refine ⟨b,?_,?_⟩
  · intro u hu ht
    have hl := transport a hi hu ht
    exact back hu hl b (fun i => h₁ _ (ht i)) (transport b hb
      (gramSchmidtNormed_orthonormal hl) (inside (u := a ∘ u) (fun j => hm _ (ht j))))
  · intro w hw ht
    have hl := transport b hb hw ht
    have ho : Orthonormal ℝ (Q (b ∘ w)) := gramSchmidtNormed_orthonormal hl
    have hmem := inside (S := S) (u := b ∘ w) (fun i => hs (w i))
    exact ⟨ho,hmem,back hw hl a (fun i => h₂ _ (ht i)) (transport a hi ho hmem)⟩

end QR

open QR in
/-- An orthonormal frame over each point of the extension puts the
linear cocycle in upper triangular form with positive diagonal. -/
theorem frame_extension (f : X ≃ₜ X) (T : X → Submodule ℝ V) (A : X → V →L[ℝ] V)
    (hc : Continuous A) (hclosed : IsClosed {p : X × V | p.2 ∈ T p.1})
    (hd : ∀ x, Module.finrank ℝ (T x) = d) (hinj : ∀ x, Set.InjOn (A x) (T x))
    (hmap : ∀ x, ∀ v ∈ T x, A x v ∈ T (f x)) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (g : Y ≃ₜ Y) (π : Y → X)
      (E : Y → Fin d → V) (R : Y → Fin d → Fin d → ℝ),
      Continuous π ∧ Surjective π ∧ Semiconj π g f ∧
      (∀ y, Orthonormal ℝ (E y)) ∧ (∀ y i, E y i ∈ T (π y)) ∧ Continuous R ∧
      (∀ y i, 0 < R y i i) ∧ (∀ y i j, j < i → R y i j = 0) ∧
      (∀ y j, A (π y) (E y j) = ∑ i, R y i j • E (g y) i) := by
  let Y := ↥(frames d T)
  let π : Y → X := fun y => y.val.1
  let E : Y → Fin d → V := fun y => y.val.2
  let w : Y → Fin d → V := fun y => A (π y) ∘ E y
  have : CompactSpace Y := isCompact_iff_compactSpace.mp (compact_frames hclosed)
  have hπ : Continuous π := continuous_subtypeVal.fst
  have hE : Continuous E := continuous_subtypeVal.snd
  have hw : Continuous w := continuous_pi fun i =>
    (hc.comp hπ).clm_apply ((continuous_apply i).comp hE)
  have hl (y : Y) : LinearIndependent ℝ (w y) :=
    transport (A (π y)).toLinearMap (hinj _) y.property.1 y.property.2
  have hQ := continuous_frame hw hl
  let G : Y → Y := fun y => ⟨(f (π y), Q (w y)), gramSchmidtNormed_orthonormal (hl y),
    inside (u := w y) (fun j => hmap _ _ (y.property.2 j))⟩
  have hG : Continuous G := ((f.continuous.comp hπ).prodMk hQ).subtype_mk _
  have hbij : Bijective G := by
    constructor
    · rintro ⟨⟨x,u⟩,hu⟩ ⟨⟨y,v⟩,hv⟩ he
      have hxy : x = y := f.injective (congrArg π he)
      subst y
      have he' : Q ((A x) ∘ u) = Q ((A x) ∘ v) := congrArg E he
      obtain ⟨b,hb,_⟩ := fibre_bijective (d := d) ((hd x).trans (hd (f x)).symm)
        (A x).toLinearMap (hinj _) (hmap x)
      have huv : u = v := (hb u hu.1 hu.2).symm.trans
        ((congrArg (fun z => Q (b ∘ z)) he').trans (hb v hv.1 hv.2))
      subst v
      rfl
    · rintro ⟨⟨x,u⟩,hu⟩
      obtain ⟨y,rfl⟩ := f.surjective x
      obtain ⟨b,_,hb⟩ := fibre_bijective (d := d) ((hd y).trans (hd (f y)).symm)
        (A y).toLinearMap (hinj _) (hmap y)
      obtain ⟨ho,ht,he⟩ := hb u hu.1 hu.2
      exact ⟨⟨(y,Q (b ∘ u)),ho,ht⟩,Subtype.ext (Prod.ext rfl he)⟩
  let g := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hbij) hG
  let R : Y → Fin d → Fin d → ℝ := fun y i j => inner ℝ (Q (w y) i) (w y j)
  have hR : Continuous R := continuous_pi fun i => continuous_pi fun j =>
    ((continuous_apply i).comp hQ).inner ((continuous_apply j).comp hw)
  exact ⟨Y,inferInstance,inferInstance,g,π,E,R,hπ,frame_onto hd,fun _ => rfl,
    fun y => y.property.1, fun y => y.property.2,hR,
    fun y => diagonal_pos (hl y),fun y => triangular (w y),fun y => expand (hl y)⟩

#print axioms frame_extension
end Closing.MET
