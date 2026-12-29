module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-!
A polynomial version of pole removal (Section 10). Stack the twelve
contact systems and one row recording their weighted response. At each
complex parameter the enlarged system has trivial kernel even if one
contact is exceptional. Solvability at infinitely many parameters implies
polynomial solvability. No bound on the multiplicity of a pole is needed.
-/
noncomputable section
namespace Closing.Analytic
open Polynomial Matrix
variable {K I R : Type*} [Field K] [Fintype I] [Fintype R]

private theorem lifted_left (A : Matrix R I K[X])
    (hin : Function.Injective (A.map (evalRingHom (0 : K))).mulVec) :
    ∃ (T : Matrix I R K[X]) (d : K[X]), d ≠ 0 ∧
      ∀ x : I → K[X], T *ᵥ (A *ᵥ x) = d • x := by
  classical
  let B := A.map (evalRingHom (0 : K))
  have hb : LinearMap.ker B.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hin
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective _ hb
  let W := LinearMap.toMatrix' L
  have hw : W * B = 1 := by
    simpa only [LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin,
      LinearMap.toMatrix'_id] using congrArg LinearMap.toMatrix' hL
  let U := W.map (C : K →+* K[X])
  let M := U * A
  have hm : M.map (evalRingHom 0) = 1 := by
    have hu : U.map (evalRingHom 0) = W := by ext; simp [U]
    change (U * A).map (evalRingHom 0) = _
    rw [Matrix.map_mul,hu]
    exact hw
  have hd : M.det ≠ 0 := by
    intro h
    have hh := (evalRingHom 0).map_det M
    rw [h,map_zero,RingHom.mapMatrix_apply,hm,det_one] at hh
    exact zero_ne_one hh
  refine ⟨M.adjugate * U,M.det,hd,fun x => ?_⟩
  rw [mulVec_mulVec,Matrix.mul_assoc,show U * A = M from rfl,adjugate_mul,
    smul_mulVec,one_mulVec]

omit [Fintype R] in
private theorem ev (f : K[X] →+* K) (M : Matrix R I K[X]) (v : I → K[X]) :
    f ∘ (M *ᵥ v) = M.map f *ᵥ (f ∘ v) := funext (f.map_mulVec M v)

omit [Fintype I] in
private theorem hev (f : K[X] →+* K) (d : K[X]) (z : I → K[X]) :
    f ∘ (d • z) = f d • (f ∘ z) := by ext; simp [Pi.smul_apply]

private theorem cleared (A : Matrix R I K[X]) (b : R → K[X])
    (hin : Function.Injective (A.map (evalRingHom (0 : K))).mulVec)
    (hs : {t : K | ∃ x, A.map (evalRingHom t) *ᵥ x = (evalRingHom t) ∘ b}.Infinite) :
    ∃ (d : K[X]) (y : I → K[X]), d ≠ 0 ∧ A *ᵥ y = d • b := by
  obtain ⟨T,d,hd,ht⟩ := lifted_left A hin
  refine ⟨d,T *ᵥ b,hd,?_⟩
  funext i
  apply eq_of_infinite_eval_eq
  refine hs.mono ?_
  rintro t ⟨x,hx⟩
  let f := evalRingHom t
  have ec : f ∘ ((C : K →+* K[X]) ∘ x) = x := by ext; simp [f]
  have ht' := congrArg (fun z => f ∘ z) (ht (C ∘ x))

  rw [ev,ev,ec,hx,hev,ec] at ht'
  change (f ∘ (A *ᵥ T *ᵥ b)) i = (f ∘ (d • b)) i
  rw [ev,ev,ht',mulVec_smul,hx,hev]

variable [IsAlgClosed K]
theorem remove_poles (A : Matrix R I K[X]) (b : R → K[X])
    (hin : ∀ t : K, Function.Injective (A.map (evalRingHom t)).mulVec)
    (hs : {t : K | ∃ x, A.map (evalRingHom t) *ᵥ x = (evalRingHom t) ∘ b}.Infinite) :
    ∃ y : I → K[X], A *ᵥ y = b := by
  obtain ⟨d,y,hd,h⟩ := cleared A b (hin 0) hs
  induction hdeg : d.natDegree using Nat.strong_induction_on generalizing d y with
  | ind n ih =>
    by_cases hc : d.degree = 0
    · have he : d = C (d.coeff 0) := eq_C_of_natDegree_eq_zero (by simp [natDegree,hc])
      have hn : d.coeff 0 ≠ 0 := by intro h0; apply hd; rw [he,h0,map_zero]
      refine ⟨C (d.coeff 0)⁻¹ • y,?_⟩
      rw [mulVec_smul,h,smul_smul,he,coeff_C_zero,← map_mul,inv_mul_cancel₀ hn,map_one,one_smul]
    · obtain ⟨t,ht⟩ := IsAlgClosed.exists_root d hc
      let f := evalRingHom t
      have h0 : f d = 0 := ht
      have hy : f ∘ y = 0 := by
        apply hin t
        rw [mulVec_zero]
        funext i
        change (A.map f *ᵥ f ∘ y) i = 0
        rw [← f.map_mulVec,h,Pi.smul_apply,smul_eq_mul,map_mul,h0,zero_mul]
      obtain ⟨d',he⟩ := dvd_iff_isRoot.mpr ht
      have hd' : d' ≠ 0 := fun hh => hd (by rw [he,hh,mul_zero])
      have hy' : ∀ i, X - C t ∣ y i := fun i => dvd_iff_isRoot.mpr (congrFun hy i)
      choose z hz using hy'
      have hzz : y = (X-C t) • z := funext hz
      rw [he,hzz,mulVec_smul,mul_smul] at h
      have hz' : A *ᵥ z = d' • b := by
        funext i
        exact mul_left_cancel₀ (X_sub_C_ne_zero t) (congrFun h i)
      refine ih d'.natDegree ?_ d' z hd' hz' rfl
      rw [← hdeg,he,natDegree_mul (X_sub_C_ne_zero t) hd',natDegree_X_sub_C]
      omega

#print axioms remove_poles
end Closing.Analytic
