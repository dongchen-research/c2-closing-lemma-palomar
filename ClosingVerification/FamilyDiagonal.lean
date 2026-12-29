module

public import ClosingVerification.VaryingShear

@[expose] public section
/-! Recovery of the continuous blocks of a family preserving the five planes. -/
noncomputable section
namespace Closing.Saddle.GraphGrowth
open Filter Topology
set_option maxHeartbeats 1400000

variable {P : Type} [TopologicalSpace P] {p : P}
variable {Y L T Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

open ContinuousLinearMap


variable {f : P → Space Y L T Z → Space Y L T Z}

def Decomposition (H : Space Y L T Z →L[ℝ] Space Y L T Z)
    (B : Y →L[ℝ] Y) (C : L →L[ℝ] Y) (D : L →L[ℝ] L) (A : T →L[ℝ] T)
    (J : Z →L[ℝ] Z) : Prop :=
  ∀ y l t z, H ((y,l),t,z) = ((B y + C l,D l),A t,J z)

theorem entries (hr : RegularAt p f)
    (hi : ∀ᶠ q in 𝓝 p, Invariant (f q)) :
    ∃ (B : P → Y →L[ℝ] Y) (C : P → L →L[ℝ] Y) (D : P → L →L[ℝ] L)
      (A : P → T →L[ℝ] T) (J : P → Z →L[ℝ] Z),
      ContinuousAt B p ∧ ContinuousAt C p ∧ ContinuousAt D p ∧
      ContinuousAt A p ∧ ContinuousAt J p ∧
      (∀ᶠ q in 𝓝 p, Decomposition (fderiv ℝ (f q) 0) (B q) (C q) (D q) (A q) (J q)) ∧
      (∀ y, B p y = (fderiv ℝ (f p) 0 ((y,0),0)).1.1) ∧
      (∀ l, C p l = (fderiv ℝ (f p) 0 ((0,l),0)).1.1) ∧
      (∀ l, D p l = (fderiv ℝ (f p) 0 ((0,l),0)).1.2) := by
  let s := fst ℝ (Y × L) (T × Z)
  let u := snd ℝ (Y × L) (T × Z)
  let i := inl ℝ (Y × L) (T × Z)
  let j := inr ℝ (Y × L) (T × Z)
  let B := fun q => ((fst ℝ Y L).comp s).comp ((fderiv ℝ (f q) 0).comp (i.comp (inl ℝ Y L)))
  let C := fun q => ((fst ℝ Y L).comp s).comp ((fderiv ℝ (f q) 0).comp (i.comp (inr ℝ Y L)))
  let D := fun q => ((snd ℝ Y L).comp s).comp ((fderiv ℝ (f q) 0).comp (i.comp (inr ℝ Y L)))
  let A := fun q => ((fst ℝ T Z).comp u).comp ((fderiv ℝ (f q) 0).comp (j.comp (inl ℝ T Z)))
  let J := fun q => ((snd ℝ T Z).comp u).comp ((fderiv ℝ (f q) 0).comp (j.comp (inr ℝ T Z)))
  have ht : ContinuousAt (fun q => (q,(0:Space Y L T Z))) p :=
    continuousAt_id.prodMk_nhds continuousAt_const
  refine ⟨B,C,D,A,J,?_,?_,?_,?_,?_,?_,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  all_goals try exact continuousAt_const.clm_comp (hr.jet.clm_comp continuousAt_const)
  filter_upwards [hi,ht.eventually (hr 0).smooth] with q hq hq'
  obtain ⟨b,c,d,a,j',hd⟩ := hq.triangular (Center.first_diff hq')
  intro y l t z
  change fderiv ℝ (f q) 0 ((y,l),t,z) =
    (((fderiv ℝ (f q) 0 ((y,0),0,0)).1.1 + (fderiv ℝ (f q) 0 ((0,l),0,0)).1.1,
      (fderiv ℝ (f q) 0 ((0,l),0,0)).1.2),
      (fderiv ℝ (f q) 0 ((0,0),t,0)).2.1,(fderiv ℝ (f q) 0 ((0,0),0,z)).2.2)
  simp only [hd,map_zero,zero_add,add_zero]

theorem diagonal_family [CompleteSpace Y]
    (hr : RegularAt p f) (hi : ∀ᶠ q in 𝓝 p, Invariant (f q))
    {B₀ : Y ≃L[ℝ] Y} {D₀ : L →L[ℝ] L} {A₀ : T →L[ℝ] T} {J₀ : Z →L[ℝ] Z}
    (h₀ : Decomposition (fderiv ℝ (f p) 0) B₀.toContinuousLinearMap 0 D₀ A₀ J₀)
    (hg : ‖B₀.symm.toContinuousLinearMap‖ * ‖D₀‖ < 1) :
    ∃ (e : P → Space Y L T Z ≃ Space Y L T Z) (B : P → Y →L[ℝ] Y)
      (D : P → L →L[ℝ] L) (A : P → T →L[ℝ] T) (J : P → Z →L[ℝ] Z),
      Coordinates p e ∧ (∀ q, e q 0 = 0) ∧ ContinuousAt B p ∧ ContinuousAt D p ∧
      ContinuousAt A p ∧ ContinuousAt J p ∧
      ∀ᶠ q in 𝓝 p, let g := e q ∘ f q ∘ (e q).symm; Invariant g ∧ Decomposition (fderiv ℝ g 0) (B q) 0 (D q) (A q) (J q) := by
  obtain ⟨B,C,D,A,J,hB,hC,hD,hA,hJ,hd,eb,ec,ed⟩ := entries hr hi
  have hb : B p = B₀.toContinuousLinearMap := by
    ext y; rw [eb]; simpa using! congrArg (fun x : Space Y L T Z => x.1.1) (h₀ y 0 0 0)
  have hc : C p = 0 := by
    ext l; rw [ec]; simpa using! congrArg (fun x : Space Y L T Z => x.1.1) (h₀ 0 l 0 0)
  have hD₀ : D p = D₀ := by
    ext l; rw [ed]; simpa using! congrArg (fun x : Space Y L T Z => x.1.2) (h₀ 0 l 0 0)
  obtain ⟨φ,hp,hφ,he⟩ := varying_shear hB hC hD ⟨B₀,hb.symm⟩ hc (by rw [hb,hD₀]; simpa using hg)
  let e := fun q => shear (T := T) (Z := Z) (φ q)
  have ht : ContinuousAt (fun q => (q,(0:Space Y L T Z))) p :=
    continuousAt_id.prodMk_nhds continuousAt_const
  refine ⟨fun q => (e q).toEquiv,B,D,A,J,shear_coordinates hp hφ,fun q => (e q).map_zero,
    hB,hD,hA,hJ,?_⟩
  filter_upwards [hi,hd,he,ht.eventually (hr 0).smooth] with q hq hq' he' hs
  obtain ⟨h₁,h₂⟩ := shear_planes (T := T) (Z := Z) (φ q)
  refine ⟨h₁.comp (hq.comp h₂),?_⟩
  intro y l t z
  have hf' : DifferentiableAt ℝ (f q) ((e q).symm 0) := by
    rw [map_zero]; exact Center.first_diff hs
  have hv := ((e q).toContinuousLinearMap.hasFDerivAt (x := f q ((e q).symm 0))).comp 0
    (hf'.hasFDerivAt.comp 0 (e q).symm.toContinuousLinearMap.hasFDerivAt)
  change fderiv ℝ (e q ∘ (f q) ∘ (e q).symm) 0 _ = _
  rw [show fderiv ℝ (e q ∘ f q ∘ (e q).symm) 0 = _ from hv.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,map_zero]
  change shear (φ q) (fderiv ℝ (f q) 0 ((y+φ q l,l),t,z)) = _
  rw [hq' _ _ _ _,map_add,add_assoc,he']
  change ((B q y + φ q (D q l) - φ q (D q l),D q l),A q t,J q z) =
    ((B q y + 0,D q l),A q t,J q z)
  rw [add_sub_cancel_right,add_zero]

#print axioms entries
#print axioms diagonal_family
end Closing.Saddle.GraphGrowth
