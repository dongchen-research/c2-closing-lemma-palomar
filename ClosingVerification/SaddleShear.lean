module

public import ClosingVerification.LinearStep

@[expose] public section
/-! Removing the last triangular entry without changing the invariant planes. -/
noncomputable section
namespace Closing.Saddle.GraphGrowth
open Filter Topology ContinuousLinearMap
open scoped NNReal
set_option maxHeartbeats 1200000
variable {Y L T Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem sylvester [CompleteSpace Y] (B : Y ≃L[ℝ] Y)
    (C : L →L[ℝ] Y) (D : L →L[ℝ] L)
    (h : ‖B.symm.toContinuousLinearMap‖ * ‖D‖ < 1) :
    ∃ φ : L →L[ℝ] Y, (∀ l, B (φ l) + C l = φ (D l)) ∧
      ‖φ‖ ≤ ‖B.symm.toContinuousLinearMap‖ * ‖C‖ /
        (1 - ‖B.symm.toContinuousLinearMap‖ * ‖D‖) := by
  let A := B.symm.toContinuousLinearMap
  let F : (L →L[ℝ] Y) → L →L[ℝ] Y := fun φ => A.comp (φ.comp D - C)
  have ht : ContractingWith (‖A‖₊*‖D‖₊) F := by
    refine ⟨h,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro f g
    rw [dist_eq_norm,dist_eq_norm,show F f - F g = A.comp ((f - g).comp D) by
      ext x; simp [F]]
    calc
      _ ≤ ‖A‖ * (‖f - g‖ * ‖D‖) := (opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ = _ := by change _ = ‖A‖ * ‖D‖ * ‖f - g‖; ring
  let φ := ht.fixedPoint F
  have he : φ = A.comp (φ.comp D - C) := ht.fixedPoint_isFixedPt.symm
  refine ⟨φ,?_,?_⟩
  · intro l
    have hu : φ l = B.symm (φ (D l) - C l) := congrArg (fun f : L →L[ℝ] Y => f l) he
    rw [hu,B.apply_symm_apply,sub_add_cancel]
  · have hb : ‖φ‖ ≤ ‖A‖ * (‖φ‖ * ‖D‖ + ‖C‖) := by
      calc
        _ = ‖A.comp (φ.comp D - C)‖ := congrArg norm he
        _ ≤ _ := (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
            (add_le_add (opNorm_comp_le _ _) le_rfl)) (norm_nonneg _))
    rw [le_div_iff₀ (sub_pos.mpr h)]
    change ‖φ‖ * (1 - ‖A‖ * ‖D‖) ≤ ‖A‖ * ‖C‖
    linarith

def shear (φ : L →L[ℝ] Y) : Space Y L T Z ≃L[ℝ] Space Y L T Z where
  toFun x := ((x.1.1 - φ x.1.2,x.1.2),x.2)
  invFun x := ((x.1.1 + φ x.1.2,x.1.2),x.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  map_add' := by intro x y; ext <;> simp <;> abel
  map_smul' := by intro c x; ext <;> simp [smul_sub]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem shear_planes (φ : L →L[ℝ] Y) :
    Invariant (shear (T := T) (Z := Z) φ) ∧
    Invariant (shear (T := T) (Z := Z) φ).symm := by
  constructor <;> intro x
  · have h : (x.1.1 - φ x.1.2,x.1.2) = 0 ↔ x.1 = 0 := by
      constructor
      · intro he
        have hl : x.1.2 = 0 := congrArg Prod.snd he
        have hy : x.1.1 - φ x.1.2 = 0 := congrArg Prod.fst he
        exact Prod.ext (by simpa [hl] using hy) hl
      · intro he; simp [he]
    exact ⟨h,Iff.rfl,Iff.rfl,Iff.rfl,and_congr h Iff.rfl⟩
  · have h : (x.1.1 + φ x.1.2,x.1.2) = 0 ↔ x.1 = 0 := by
      constructor
      · intro he
        have hl : x.1.2 = 0 := congrArg Prod.snd he
        have hy : x.1.1 + φ x.1.2 = 0 := congrArg Prod.fst he
        exact Prod.ext (by simpa [hl] using hy) hl
      · intro he; simp [he]
    exact ⟨h,Iff.rfl,Iff.rfl,Iff.rfl,and_congr h Iff.rfl⟩

theorem Invariant.comp {f g : Space Y L T Z → Space Y L T Z}
    (hf : Invariant f) (hg : Invariant g) : Invariant (f ∘ g) := by
  intro x
  obtain ⟨a,b,c,d,e⟩ := hf (g x)
  obtain ⟨j,k,l,m,n⟩ := hg x
  exact ⟨a.trans j,b.trans k,c.trans l,d.trans m,e.trans n⟩

theorem diagonalize [CompleteSpace Y] {f : Space Y L T Z → Space Y L T Z}
    (hf : DifferentiableAt ℝ f 0) (h : Invariant f)
    (B : Y ≃L[ℝ] Y) (C : L →L[ℝ] Y) (D : L →L[ℝ] L)
    (A : T →L[ℝ] T) (J : Z →L[ℝ] Z)
    (hB : ‖B.symm.toContinuousLinearMap‖ * ‖D‖ < 1)
    (hd : ∀ y l t z, fderiv ℝ f 0 ((y,l),t,z) = ((B y + C l,D l),A t,J z)) :
    ∃ φ : L →L[ℝ] Y, ‖φ‖ ≤ ‖B.symm.toContinuousLinearMap‖ * ‖C‖ /
      (1 - ‖B.symm.toContinuousLinearMap‖ * ‖D‖) ∧
      let e := shear (T := T) (Z := Z) φ
      let g := e ∘ f ∘ e.symm
      Invariant g ∧ ∀ y l t z, fderiv ℝ g 0 ((y,l),t,z) = ((B y,D l),A t,J z) := by
  obtain ⟨φ,hφ,hb⟩ := sylvester B C D hB
  refine ⟨φ,hb,?_⟩
  intro e g
  obtain ⟨h₁,h₂⟩ := shear_planes (T := T) (Z := Z) φ
  refine ⟨h₁.comp (h.comp h₂),?_⟩
  intro y l t z
  have hf' : DifferentiableAt ℝ f (e.symm 0) := by simpa using hf
  have hv := (e.toContinuousLinearMap.hasFDerivAt (x := f (e.symm 0))).comp 0
    (hf'.hasFDerivAt.comp 0 e.symm.toContinuousLinearMap.hasFDerivAt)
  rw [show fderiv ℝ g 0 = _ from hv.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,map_zero]
  change shear φ (fderiv ℝ f 0 ((y+φ l,l),t,z)) = _
  rw [hd,map_add,add_assoc,hφ]
  change ((B y + φ (D l) - φ (D l),D l),A t,J z) = _
  rw [add_sub_cancel_right]

#print axioms sylvester
#print axioms diagonalize
end Closing.Saddle.GraphGrowth
