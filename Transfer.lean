module

public import Full
public import Mathlib.Algebra.Algebra.Rat
public import Section10Clock
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
/-!
Rank transfer over rational coefficients. The specializing values are
allowed to be complex even when the generic tuple is real.
-/
noncomputable section
namespace C2.Transfer
open Matrix MvPolynomial Module
variable {S : Type} (x z : S → ℂ)
def represents (a b : ℂ) : Prop :=
  ∃ p q : MvPolynomial S ℚ, aeval z q ≠ 0 ∧ a * aeval x q = aeval x p ∧ b * aeval z q = aeval z p

theorem scalar_rep (b : ℚ) : represents x z (algebraMap ℚ ℂ b) (algebraMap ℚ ℂ b) := by
  exact ⟨C b,1,by simp,by simp,by simp⟩

theorem variable_rep (i : S) : represents x z (x i) (z i) := by
  exact ⟨X i,1,by simp,by simp,by simp⟩

variable {x z} {a b c d : ℂ}

theorem represents.mul (ha : represents x z a b) (hc : represents x z c d) :
    represents x z (a*c) (b*d) := by
  obtain ⟨p,q,hq,e,g⟩ := ha
  obtain ⟨v,w,hw,f,h⟩ := hc
  exact ⟨p*v,q*w,by rw [map_mul]; exact mul_ne_zero hq hw,
    by rw [map_mul,map_mul,mul_mul_mul_comm,e,f],
    by rw [map_mul,map_mul,mul_mul_mul_comm,g,h]⟩

theorem represents.sub (ha : represents x z a b) (hc : represents x z c d) :
    represents x z (a-c) (b-d) := by
  obtain ⟨p,q,hq,e,g⟩ := ha
  obtain ⟨v,w,hw,f,h⟩ := hc
  exact ⟨p*w-v*q,q*w,by rw [map_mul]; exact mul_ne_zero hq hw,
    by simp only [map_sub,map_mul,← e,← f]; ring,
    by simp only [map_sub,map_mul,← g,← h]; ring⟩

theorem represents.inv (ha : represents x z a b) (hb : b ≠ 0)
    (hx : AlgebraicIndependent ℚ x) : represents x z a⁻¹ b⁻¹ := by
  obtain ⟨p,q,hq,e,g⟩ := ha
  have hp : aeval z p ≠ 0 := by rw [← g]; exact mul_ne_zero hb hq
  have hn : a ≠ 0 := by
    intro h
    have he : p = 0 := hx (by rw [← e,h,zero_mul,map_zero])
    exact hp (by rw [he,map_zero])
  exact ⟨q,p,hp,by rw [← e,inv_mul_cancel_left₀ hn],by rw [← g,inv_mul_cancel_left₀ hb]⟩

variable (x z)
def pairs (x z : S → ℂ) : Subring (ℂ × ℂ) where
  carrier := {t | represents x z t.1 t.2}
  one_mem' := by simpa using scalar_rep x z 1
  zero_mem' := by simpa using scalar_rep x z 0
  mul_mem' := fun ha hb => represents.mul ha hb
  add_mem' := by
    intro a b ha hb
    have h0 : represents x z 0 0 := by simpa using scalar_rep x z 0
    simpa using represents.sub ha (represents.sub h0 hb)
  neg_mem' := by
    intro a ha
    have h0 : represents x z 0 0 := by simpa using scalar_rep x z 0
    simpa using represents.sub h0 ha

variable {x z}
theorem represents.preserve_nonzero (hx : AlgebraicIndependent ℚ x)
    (ha : represents x z a b) (hb : b ≠ 0) : a ≠ 0 := by
  obtain ⟨p,q,hq,e,g⟩ := ha
  intro h
  have he : p = 0 := hx (by rw [← e,h,zero_mul,map_zero])
  exact mul_ne_zero hb hq (by rw [g,he,map_zero])

theorem represents.add (ha : represents x z a b) (hc : represents x z c d) :
    represents x z (a+c) (b+d) := by
  exact (pairs x z).add_mem (show (a,b) ∈ pairs x z from ha)
    (show (c,d) ∈ pairs x z from hc)

theorem represents.neg (ha : represents x z a b) : represents x z (-a) (-b) :=
  (pairs x z).neg_mem (show (a,b) ∈ pairs x z from ha)

theorem represents.pow (ha : represents x z a b) (m : ℕ) : represents x z (a^m) (b^m) :=
  (pairs x z).pow_mem (show (a,b) ∈ pairs x z from ha) m

theorem rep0 : represents x z 0 0 := by simpa using scalar_rep x z 0
theorem rep1 : represents x z 1 1 := by simpa using scalar_rep x z 1
theorem rep2 : represents x z 2 2 := by simpa using scalar_rep x z 2

theorem specialization_injective {I J : Type} [Fintype I] [Fintype J]
    (hx : AlgebraicIndependent ℚ x) (A B : Matrix J I ℂ)
    (h : ∀ i j, represents x z (A i j) (B i j))
    (hin : Function.Injective B.mulVec) :
    Function.Injective A.mulVec := by
  classical
  have hb : LinearMap.ker B.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hin
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective _ hb
  let U := LinearMap.toMatrix' L
  have hw : U * B = 1 := by
    simpa only [LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin,
      LinearMap.toMatrix'_id] using congrArg LinearMap.toMatrix' hL
  have hs : ⊤ ≤ Submodule.span ℂ (Set.range B.row) := by
    rw [← range_vecMulLinear]
    exact (LinearMap.range_eq_top.mpr
      (show Function.Surjective B.vecMulLinear from
        Matrix.vecMul_surjective_iff_exists_left_inverse.mpr ⟨U,hw⟩)).ge
  let b := Basis.ofSpan hs
  let e := b.indexEquiv (Pi.basisFun ℂ I)
  have hs' (i : I) : ∃ j, B.row j = (b.reindex e) i := by
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset hs (Set.mem_range_self _)
  choose sel hsel using hs'
  have hu : IsUnit (B.submatrix sel id) := by
    apply linearIndependent_row_iff_isUnit.mp
    rw [show (B.submatrix sel id).row = b.reindex e from funext hsel]
    exact (b.reindex e).linearIndependent
  let W : Matrix I I (pairs x z) := Matrix.of fun i j => ⟨(A (sel i) j,B (sel i) j),h _ _⟩
  let f := (RingHom.fst ℂ ℂ).comp (pairs x z).subtype
  let g := (RingHom.snd ℂ ℂ).comp (pairs x z).subtype
  have he : g W.det ≠ 0 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show W.map g = B.submatrix sel id from rfl]
    exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hpair : represents x z (f W.det) (g W.det) := W.det.property
  have hn := hpair.preserve_nonzero hx he
  rw [RingHom.map_det,RingHom.mapMatrix_apply,show W.map f = A.submatrix sel id from rfl] at hn
  have hh := Matrix.mulVec_injective_iff.mpr (Matrix.linearIndependent_cols_of_det_ne_zero hn)
  intro u v huv
  apply hh
  exact congrArg (fun w => w ∘ sel) huv

theorem transfer {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (hx : AlgebraicIndependent ℚ x) (A B : (I → ℂ) →ₗ[ℂ] (J → ℂ))
    (h : ∀ i j, represents x z (A (Pi.single j 1) i) (B (Pi.single j 1) i))
    (hin : ∀ v, B v=0 → v=0) (v) (hv : A v = 0) : v=0 := by
  have hb : Function.Injective B := by
    intro u w he
    exact sub_eq_zero.mp <| hin (u-w) (by rw [map_sub,he,sub_self])
  have hm : Function.Injective (LinearMap.toMatrix' B).mulVec := by
    intro u w he
    apply hb
    simpa only [LinearMap.toMatrix'_mulVec] using he
  apply specialization_injective hx A.toMatrix' B.toMatrix' h hm
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,hv,map_zero]

#print axioms transfer
end C2.Transfer
