module

public import Section10Modes
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.FinCases

@[expose] public section
/-! Generic projection of the four- and six-dimensional spaces of
clock coefficients. No numerical determinant evaluation is used.
A left inverse gives a specialization to the identity matrix. -/

namespace Closing.Analytic.Polar
open Matrix MvPolynomial
variable {K L σ n : Type*} [Field K] [Field L] [Algebra K L]
variable [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n]

/-- The projection entries are algebraically independent over the
coefficient field of the columns. The columns remain independent
after projection. -/
theorem generic_matrix (M : Matrix σ n K) (P : Matrix n σ L)
    (hp : AlgebraicIndependent K (fun t : n × σ => P t.1 t.2))
    (hm : Function.Injective (M.map (algebraMap K L)).mulVec) :
    Function.Injective (P * M.map (algebraMap K L)).mulVec := by
  let A := M.map (algebraMap K L)
  obtain ⟨q,hq⟩ := LinearMap.exists_leftInverse_of_injective (A.mulVecLin)
    (LinearMap.ker_eq_bot.mpr hm)
  let Q := LinearMap.toMatrix' q
  have hQ : Q*A=1 := by
    apply Matrix.toLin'.injective
    change (Q*A).mulVecLin = (1 : Matrix n n L).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_one]
    rw [show Q = _ from rfl,LinearMap.mulVecLin_toMatrix']
    exact hq
  let Xmat : Matrix n σ (MvPolynomial (n × σ) K) := Matrix.of fun i j => X (i,j)
  let F := (Xmat * M.map (C : K →+* MvPolynomial (n × σ) K)).det
  have hF (R : Matrix n σ L) :
      aeval (fun t : n × σ => R t.1 t.2) F = (R*A).det := by
    unfold F
    rw [AlgHom.map_det]
    congr 1
    ext i k
    change aeval (fun t : n × σ => R t.1 t.2)
      ((Xmat * M.map (C : K →+* MvPolynomial (n × σ) K)) i k) = _
    simp [Matrix.mul_apply, Xmat, A, map_sum]
  apply Matrix.mulVec_injective_of_det_ne_zero
  intro hn
  have hf := hp.eq_zero_of_aeval_eq_zero F ((hF P).trans hn)
  have hu := hF Q
  rw [hf,map_zero,hQ,Matrix.det_one] at hu
  exact zero_ne_one hu

variable {V Y : Type*} [AddCommGroup V] [Module L V] [AddCommGroup Y] [Module L Y]

/-- A coordinates map and a restriction of the projection to the
relevant rows suffice. The condition hK just says that the columns
in the chosen coordinates are defined over K. -/
theorem generic_projection
    (coords : V →ₗ[L] (σ → L)) (hc : Function.Injective coords)
    (U : (n → L) →ₗ[L] V) (hu : Function.Injective U)
    (P : V →ₗ[L] Y) (pick : Y → n → L) (A : Matrix n σ L)
    (hA : AlgebraicIndependent K (fun t : n × σ => A t.1 t.2))
    (hK : ∀ i j, coords (U (Pi.single j 1)) i ∈ Set.range (algebraMap K L))
    (hP : ∀ x, pick (P x) = A *ᵥ coords x) : Set.InjOn P (Set.range U) := by
  choose m hm using hK
  let M : Matrix σ n K := Matrix.of m
  have he : M.map (algebraMap K L) = LinearMap.toMatrix' (coords.comp U) := by
    ext i j
    exact hm i j
  have hh : Function.Injective (M.map (algebraMap K L)).mulVec := by
    rw [he]
    intro x y h
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at h
    exact hu (hc h)
  have hi := generic_matrix M A hA hh
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  apply congrArg U
  apply hi
  rw [←mulVec_mulVec,←mulVec_mulVec,he,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  simpa only [hP,LinearMap.comp_apply] using congrArg pick h

#print axioms generic_matrix
#print axioms generic_projection

variable (b c : Base L)

/-- The four clock columns, followed by two exceptional columns. -/
def sixColumns (δ ν : L) (B C : Result L) : (Fin 6 → L) →ₗ[L] Result L where
  toFun x := emitLinear δ ν b c (x 0,x 1,x 2,x 3) + x 4 • B + x 5 • C
  map_add' := by
    intro x y
    change emitLinear δ ν b c ((x 0,x 1,x 2,x 3)+(y 0,y 1,y 2,y 3)) +
      (x 4+y 4) • B + (x 5+y 5) • C = _
    rw [map_add,add_smul,add_smul]
    abel
  map_smul' := by
    intro t x
    change emitLinear δ ν b c (t • (x 0,x 1,x 2,x 3)) +
      (t*x 4) • B + (t*x 5) • C = t • _
    rw [map_smul,mul_smul,mul_smul,smul_add,smul_add]

theorem six_injective {δ ν : L} (htwo : (2:L) ≠ 0) (hδ : δ ≠ 0)
    {B C : Result L} {r s : L} (hs : s ≠ 0)
    (hB : slots B = (2,0)) (hC : slots C = (2*r,2*s)) :
    Function.Injective (sixColumns b c δ ν B C) := by
  intro x y e
  change emitLinear δ ν b c (x 0,x 1,x 2,x 3) + x 4 • B + x 5 • C =
         emitLinear δ ν b c (y 0,y 1,y 2,y 3) + y 4 • B + y 5 • C at e
  have he := congrArg slots e
  change (0,0) + x 4 • slots B + x 5 • slots C =
    (0,0) + y 4 • slots B + y 5 • slots C at he
  rw [hB,hC] at he
  simp only [Prod.mk_add_mk,Prod.smul_mk,Prod.mk.injEq,smul_eq_mul,mul_zero,zero_add] at he
  have h₅ : x 5 = y 5 := mul_right_cancel₀ (mul_ne_zero htwo hs) he.2
  rw [h₅] at he e
  have h₄ : x 4 = y 4 := mul_right_cancel₀ htwo (add_right_cancel he.1)
  rw [h₄] at e
  have hh := emit_injective b c htwo hδ (add_right_cancel (add_right_cancel e))
  simp only [Prod.mk.injEq] at hh
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hh
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅

theorem generic_pair {δ ν : L} (htwo : (2:L) ≠ 0) (hδ : δ ≠ 0)
    {B C : Result L} {r s : L} (hs : s ≠ 0)
    (hB : slots B = (2,0)) (hC : slots C = (2*r,2*s))
    (coords : Result L →ₗ[L] (σ → L)) (hc : Function.Injective coords)
    (P : Result L →ₗ[L] Y) (pick : Y → Fin 6 → L) (A : Matrix (Fin 6) σ L)
    (hA : AlgebraicIndependent K (fun t : Fin 6 × σ => A t.1 t.2))
    (hK : ∀ i j, coords (sixColumns b c δ ν B C (Pi.single j 1)) i ∈ Set.range (algebraMap K L))
    (hP : ∀ x, pick (P x) = A *ᵥ coords x) :
    Set.InjOn P (pairSpace b c δ ν B C) := by
  have hi := generic_projection coords hc (sixColumns b c δ ν B C)
    (six_injective b c htwo hδ hs hB hC) P pick A hA hK hP
  apply hi.mono
  rintro _ ⟨⟨⟨w,x,y,z⟩,m,n⟩,rfl⟩
  exact ⟨![w,x,y,z,m,n],rfl⟩

#print axioms six_injective
#print axioms generic_pair
end Closing.Analytic.Polar
