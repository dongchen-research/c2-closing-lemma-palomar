module

public import Reduced
public import Separate

@[expose] public section
/-! A family of contact derivatives as a polynomial pencil on the conic. -/
noncomputable section
namespace Closing.Analytic.Polar
open Matrix Polynomial

structure Family (D K : Type) [Field K] where
  p : D → Contact K
  r : D → K
  s : D → K
  g : Row K
  f : Row K
  b : Base K
  c : Base K
  a₀ : K
  a₁ : K
  a₂ : K
  obs : D → Fin 11 → K

namespace Family
variable {D K : Type} [Field K] (F : Family D K)

def extend (L : Type) [Field L] [Algebra K L] : Family D L where
  p d := extendContact (algebraMap K L) (F.p d)
  r d := algebraMap K L (F.r d)
  s d := algebraMap K L (F.s d)
  g := extendRow (algebraMap K L) F.g
  f := extendRow (algebraMap K L) F.f
  b := extendBase (algebraMap K L) F.b
  c := extendBase (algebraMap K L) F.c
  a₀ := algebraMap K L F.a₀
  a₁ := algebraMap K L F.a₁
  a₂ := algebraMap K L F.a₂
  obs d j := algebraMap K L (F.obs d j)

def red (d : D) (h u v : K) : (Option (Fin 11) → K) →ₗ[K] Result K :=
  reduced (F.p d) F.g F.f F.b F.c F.a₀ F.a₁ F.a₂ (F.r d) (F.s d) h u v

def mat (d : D) (h u v : K) : Matrix (Fin 22) (Option (Fin 11)) K :=
  LinearMap.toMatrix' (coords22.comp (F.red d h u v))

def pencil : Pencil D (Fin 11) (Fin 22) K where
  A d r j := ⟨F.mat d 1 0 0 r (some j),F.mat d 0 1 0 r (some j),F.mat d 0 0 1 r (some j)⟩
  B d r := F.mat d 0 0 0 r none
  obs := F.obs

theorem mat_apply (d : D) (h u v : K) (r : Fin 22) (i : Option (Fin 11)) :
    F.mat d h u v r i = coords22 (F.red d h u v (Pi.single i 1)) r := rfl

theorem mat_mulVec (d : D) (h u v : K) (w : Option (Fin 11) → K) :
    F.mat d h u v *ᵥ w = coords22 (F.red d h u v w) :=
  LinearMap.toMatrix'_mulVec _ _

theorem mat_none (d : D) (h u v : K) (r : Fin 22) :
    F.mat d h u v r none = F.pencil.B d r := by
  have hz : (Pi.single none (1:K) : Option (Fin 11) → K) ∘ some = 0 := by
    funext i; simp
  change _ = F.mat d 0 0 0 r none
  simp only [mat_apply,red,reduced_apply,hz,derivative_coords_zero]

theorem mat_some (d : D) (h u v : K) (r : Fin 22) (i : Fin 11) :
    F.mat d h u v r (some i) = (F.pencil.A d r i).at3 h u v := by
  have hz : (Pi.single (some i) (1:K) : Option (Fin 11) → K) none = 0 := by simp
  simp only [pencil,mat_apply,red,reduced_apply,hz,zero_smul,add_zero,Lin3.at3]
  rw [clock_linear]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem atParam_eq (d : D) (t : K) :
    F.pencil.atParam t d = F.mat d (1+t^2) (1-t^2) (2*t) := by
  ext r i
  cases i with
  | none => rw [mat_none]; simp [Pencil.atParam,Pencil.mat]
  | some i => rw [mat_some]; simp [Pencil.atParam,Pencil.mat,Lin3.eval]

theorem infinity_eq (d : D) :
    F.pencil.infinity d = F.mat d 1 (-1) 0 := by
  ext r i
  cases i with
  | none => rw [mat_none]; rfl
  | some i => rw [mat_some]; simp [Pencil.infinity,Lin3.at3,sub_eq_add_neg]

theorem atParam_mulVec (d : D) (t : K) (w : Option (Fin 11) → K) :
    (F.pencil.atParam t d) *ᵥ w = coords22 (F.red d (1+t^2) (1-t^2) (2*t) w) := by
  rw [F.atParam_eq,F.mat_mulVec]

theorem infinity_mulVec (d : D) (w : Option (Fin 11) → K) :
    F.pencil.infinity d *ᵥ w = coords22 (F.red d 1 (-1) 0 w) := by
  rw [F.infinity_eq,F.mat_mulVec]

variable {L : Type} [Field L] [Algebra K L]

theorem extend_mat (L : Type) [Field L] [Algebra K L] (d : D) (h u v : K) :
    (F.mat d h u v).map (algebraMap K L) = (F.extend L).mat d
      (algebraMap K L h) (algebraMap K L u) (algebraMap K L v) := by
  ext r j
  rw [Matrix.map_apply, mat_apply, mat_apply]
  dsimp only [red,extend]
  rw [extend_reduced_columns,extend_coords]

theorem extend_A (L : Type) [Field L] [Algebra K L] (d : D) (r : Fin 22) (i : Fin 11) :
    (F.extend L).pencil.A d r i =
      ⟨algebraMap K L (F.pencil.A d r i).h,algebraMap K L (F.pencil.A d r i).u,
       algebraMap K L (F.pencil.A d r i).v⟩ := by
  have eh := F.extend_mat L d 1 0 0
  have eu := F.extend_mat L d 0 1 0
  have ev := F.extend_mat L d 0 0 1
  simp only [map_zero,map_one] at eh eu ev
  simp only [pencil,←eh,←eu,←ev,Matrix.map_apply]

theorem extend_B (L : Type) [Field L] [Algebra K L] (d : D) (r : Fin 22) :
    (F.extend L).pencil.B d r = algebraMap K L (F.pencil.B d r) := by
  have eh := F.extend_mat L d 0 0 0
  simp only [map_zero] at eh
  simp only [pencil,←eh,Matrix.map_apply]

theorem aeval_eq (d : D) (t : L) :
    (F.pencil.mat d).map (aeval t) = (F.extend L).mat d (1+t^2) (1-t^2) (2*t) := by
  ext r i
  cases i with
  | none =>
    rw [mat_none,extend_B]
    simp only [Pencil.mat,Matrix.map_apply,Matrix.of_apply,aeval_C]
  | some i =>
    rw [mat_some,extend_A]
    simp only [Pencil.mat,Matrix.map_apply,Matrix.of_apply,Lin3.pol,Lin3.at3,
      map_add,map_mul,map_sub,map_pow,aeval_C,aeval_X,map_ofNat]
    ring

theorem extend_infinity (L : Type) [Field L] [Algebra K L] (d : D) :
    (F.pencil.infinity d).map (algebraMap K L) = (F.extend L).mat d 1 (-1) 0 := by
  rw [infinity_eq,extend_mat,map_one,map_neg,map_one,map_zero]

theorem aeval_mulVec (d : D) (t : L) (w : Option (Fin 11) → L) :
    (F.pencil.mat d).map (aeval t) *ᵥ w =
      coords22 ((F.extend L).red d (1+t^2) (1-t^2) (2*t) w) := by
  rw [F.aeval_eq,mat_mulVec]

theorem extend_infinity_mulVec (d : D) (w : Option (Fin 11) → L) :
    (F.pencil.infinity d).map (algebraMap K L) *ᵥ w =
      coords22 ((F.extend L).red d 1 (-1) 0 w) := by
  rw [F.extend_infinity,mat_mulVec]

#print axioms atParam_mulVec
#print axioms aeval_mulVec
#print axioms extend_infinity_mulVec

/-- The data already used for the rank calculation at one contact.
T is the subfield over which τ is transcendental. -/
structure RankData (F : Family D K) (T : Type) [Field T] [Algebra T K] where
  two : (2:K) ≠ 0
  data : ∀ d, Generic T (F.p d) F.g F.f
  shape : ∀ d, Shape (F.p d) F.g F.f (data d).τ
  r : ∀ d, (shape d).r = F.r d
  s : ∀ d, (shape d).s = F.s d
  nonisotropic : ∀ d, (F.r d)^2+(F.s d)^2 ≠ 0
  hx : ∀ d, 2*(F.p d).x-1 ≠ 0
  hy : ∀ d, 2*(F.p d).y-1 ≠ 0
  hδ : ∀ d, (F.p d).δ ≠ 0
  hd : ∀ d, (F.p d).d = (F.p d).c^2
  simple : ∀ d, 4*(F.p d).c^3-2*F.a₂*(F.p d).c-F.a₁ ≠ 0

structure Labels (F : Family D K) : Prop where
  binary : ∀ d, (F.p d).x*(F.p d).y = 0
  separate : ∀ d e, d ≠ e → (F.p d).x ≠ (F.p e).x ∨ (F.p d).y ≠ (F.p e).y ∨
      (F.p d).c+(F.p d).d ≠ (F.p e).c+(F.p e).d

section Base
variable {T : Type} [Field T] [Algebra T K]

theorem mat_injective (R : F.RankData T) (d : D) (h u v : K) (hu : h ≠ 0 ∨ u ≠ 0) :
    Function.Injective (F.mat d h u v).mulVec := by
  have hne : (R.shape d).r^2 + (R.shape d).s^2 ≠ 0 := by
    rw [R.r,R.s]
    exact R.nonisotropic d
  have hi := reduced_injective (F.p d) F.g F.f F.b F.c R.two (R.data d) (R.shape d)
    F.a₀ F.a₁ F.a₂ h u v hu hne (R.hx d) (R.hy d) (R.hδ d) (R.hd d) (R.simple d)
  rw [R.r,R.s] at hi
  intro x y he
  rw [F.mat_mulVec,F.mat_mulVec] at he
  exact hi (coords22_inj he)

theorem atParam_injective (R : F.RankData T) (d : D) (t : K) :
    Function.Injective (F.pencil.atParam t d).mulVec := by
  rw [F.atParam_eq]
  apply F.mat_injective R
  by_contra! he
  exact R.two (by linear_combination he.1 + he.2)

theorem mat_range (R : F.RankData T) (d : D) (h u v : K) (hu : h ≠ 0 ∨ u ≠ 0) :
    Set.range (F.mat d h u v).mulVec = coords22 ''
      Set.range (derivative (F.p d) F.g F.f F.b F.c F.a₀ F.a₁ F.a₂ h u v) := by
  have hne : (R.shape d).r^2 + (R.shape d).s^2 ≠ 0 := by
    rw [R.r,R.s]
    exact R.nonisotropic d
  have hr := reduced_range (F.p d) F.g F.f F.b F.c (R.shape d) F.a₀ F.a₁ F.a₂ h u v hu hne
  rw [R.r,R.s] at hr
  rw [←hr,←Set.range_comp]
  exact congrArg Set.range (funext (F.mat_mulVec d h u v))

omit [Algebra T K] in
theorem scale_range (d : D) (h u v t : K) (ht : t ≠ 0) :
    Set.range (derivative (F.p d) F.g F.f F.b F.c F.a₀ F.a₁ F.a₂ (t*h) (t*u) (t*v)) =
    Set.range (derivative (F.p d) F.g F.f F.b F.c F.a₀ F.a₁ F.a₂ h u v) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    refine ⟨mix (coords 0 0 0 0 0) x t,?_⟩
    rw [derivative_mix,derivative_coords_zero,zero_add,scale_derivative]
  · rintro _ ⟨x,rfl⟩
    refine ⟨mix (coords 0 0 0 0 0) x t⁻¹,?_⟩
    rw [scale_derivative,derivative_mix,derivative_coords_zero,zero_add,smul_inv_smul₀ ht]

theorem atParam_range (R : F.RankData T) (d : D) :
    Set.range (F.pencil.atParam 1 d).mulVec = coords22 ''
      Set.range (derivative (F.p d) F.g F.f F.b F.c F.a₀ F.a₁ F.a₂ 1 0 1) := by
  have hs := F.scale_range d 1 0 1 2 R.two
  rw [mul_one,mul_zero] at hs
  rw [F.atParam_eq,one_pow,one_add_one_eq_two,sub_self,mul_one,
    F.mat_range R d 2 0 2 (Or.inl R.two),hs]

theorem atParam_distinct (R : F.RankData T) (S : F.Labels) (d e : D) (h : d ≠ e) :
    (F.pencil.atParam 1 d).mulVecLin.range ≠ (F.pencil.atParam 1 e).mulVecLin.range := by
  intro hh
  have he : Set.range (F.pencil.atParam 1 d).mulVec = Set.range (F.pencil.atParam 1 e).mulVec :=
    congrArg (fun s : Submodule K (Fin 22 → K) => (s : Set (Fin 22 → K))) hh
  rw [F.atParam_range R,F.atParam_range R,Set.image_eq_image coords22_inj] at he
  exact concrete_images (F.p d) F.g F.f F.b F.c F.a₀ F.a₁ F.a₂ R.two
    (S.binary d) (S.binary e) (R.hx d) (R.hy d) (S.separate d e h) he
end Base

#print axioms atParam_injective
#print axioms atParam_distinct

section Descent
variable {I J : Type} [Fintype I] [DecidableEq I]

omit [Algebra K L] [DecidableEq I] in
theorem descend_injective (φ : K →+* L) (M : Matrix J I K)
    (hi : Function.Injective (M.map φ).mulVec) : Function.Injective M.mulVec := by
  have map_mv (x : I → K) : (M.map φ) *ᵥ (φ ∘ x) = φ ∘ (M *ᵥ x) := by
    funext j
    simp only [Matrix.mulVec,dotProduct,Function.comp_apply,map_sum,map_mul,Matrix.map_apply]
  intro x y he
  have hm : φ ∘ x = φ ∘ y := hi (by rw [map_mv,map_mv,he])
  exact funext fun i => φ.injective (congrFun hm i)

omit [Algebra K L] in
theorem lift_range_le (φ : K →+* L) (M N : Matrix J I K)
    (hle : M.mulVecLin.range ≤ N.mulVecLin.range) :
    (M.map φ).mulVecLin.range ≤ (N.map φ).mulVecLin.range := by
  have hh (j : I) : ∃ x, N *ᵥ x = M.col j := by
    change M.col j ∈ N.mulVecLin.range
    apply hle
    exact ⟨Pi.single j 1,M.mulVec_single_one j⟩
  choose x hx using hh
  let A : Matrix I I K := Matrix.of fun i j => x j i
  have ha : M = N*A := by
    ext i j
    exact (congrFun (hx j) i).symm
  rw [ha,Matrix.map_mul,Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

omit [Algebra K L] in
theorem descend_distinct (φ : K →+* L) (M N : Matrix J I K)
    (hne : (M.map φ).mulVecLin.range ≠ (N.map φ).mulVecLin.range) :
    M.mulVecLin.range ≠ N.mulVecLin.range := by
  intro he
  exact hne (le_antisymm (lift_range_le φ M N he.le) (lift_range_le φ N M he.ge))
end Descent

theorem extend_atParam (d : D) (t : K) :
    (F.pencil.atParam t d).map (algebraMap K L) =
      (F.extend L).pencil.atParam (algebraMap K L t) d := by
  rw [F.atParam_eq,atParam_eq,extend_mat]
  simp only [map_add,map_sub,map_mul,map_one,map_pow,map_ofNat]

theorem extend_labels (L : Type) [Field L] [Algebra K L] (S : F.Labels) : (F.extend L).Labels := by
  have inj := (algebraMap K L).injective
  constructor
  · intro d
    dsimp only [extend,extendContact]
    rw [←map_mul,S.binary,map_zero]
  · intro d e h
    dsimp only [extend,extendContact]
    rw [←map_add,←map_add]
    exact (S.separate d e h).imp (fun he hz => he (inj hz))
      (fun h => h.imp (fun he hz => he (inj hz)) (fun he hz => he (inj hz)))

variable {T : Type} [Field T] [Algebra T L]

theorem hr (R : (F.extend L).RankData T) (d : D) (t : L) :
    Function.Injective ((F.pencil.mat d).map (aeval (R := K) t)).mulVec := by
  rw [F.aeval_eq,←atParam_eq]
  exact (F.extend L).atParam_injective R d t

theorem hi (R : (F.extend L).RankData T) (d : D) :
    Function.Injective ((F.pencil.infinity d).map (algebraMap K L)).mulVec := by
  rw [F.extend_infinity]
  exact (F.extend L).mat_injective R d 1 (-1) 0 (Or.inl one_ne_zero)

theorem ha (R : (F.extend L).RankData T) (d : D) :
    Function.Injective (F.pencil.atParam 1 d).mulVec := by
  apply descend_injective (algebraMap K L)
  rw [F.extend_atParam]
  exact (F.extend L).atParam_injective R d _

theorem hs (R : (F.extend L).RankData T) (S : F.Labels) (d e : D) (h : d ≠ e) :
    (F.pencil.atParam 1 d).mulVecLin.range ≠ (F.pencil.atParam 1 e).mulVecLin.range := by
  apply descend_distinct (algebraMap K L)
  rw [F.extend_atParam,F.extend_atParam,map_one]
  exact (F.extend L).atParam_distinct R (F.extend_labels L S) d e h

#print axioms hr
#print axioms hi
#print axioms ha
#print axioms hs

omit [Algebra T L] [Algebra K L] in
theorem hne (hne : ∀ d, F.obs d ≠ 0) (d : D) : F.pencil.measure d ≠ 0 := by
  intro he
  apply hne d
  exact funext fun i => congrFun he (some i)

theorem hs_lift (R : (F.extend L).RankData T) (S : (F.extend L).Labels)
    (d e : D) (h : d ≠ e) :
    (F.pencil.atParam 1 d).mulVecLin.range ≠ (F.pencil.atParam 1 e).mulVecLin.range := by
  apply descend_distinct (algebraMap K L)
  rw [F.extend_atParam,F.extend_atParam,map_one]
  exact (F.extend L).atParam_distinct R S d e h

#print axioms hne
#print axioms hs_lift
end Family
end Closing.Analytic.Polar
