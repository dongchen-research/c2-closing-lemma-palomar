module

public import Conic
public import GenericProjection

@[expose] public section
/-! Section 10.1 through the first part of 10.3. The pencil over F has
one constant column and eleven ordinary columns. The projected pencil
is over K, an algebraically closed extension. The observation is weighted
separately at each contact. -/
noncomputable section
open Matrix Polynomial
namespace Closing.Analytic.Pencil
variable {F K D I L : Type*} [Field F] [Field K] [Algebra F K] [Fintype I] [Fintype L]
variable (M : Pencil D I L F) (P : Matrix (Fin 12) L K) (w : D → K)
def project : Pencil D I (Fin 12) K where
  A d r i := ⟨∑ j, P r j * algebraMap F K (M.A d j i).h,
               ∑ j, P r j * algebraMap F K (M.A d j i).u,
               ∑ j, P r j * algebraMap F K (M.A d j i).v⟩
  B d r := ∑ j, P r j * algebraMap F K (M.B d j)
  obs d i := w d * algebraMap F K (M.obs d i)

omit [Fintype I] in
theorem projected_eval (d : D) (t : K) :
    (M.project P w).atParam t d = P * (M.mat d).map (aeval t) := by
  ext r i
  cases i with
  | none =>
    simp only [project,atParam,Matrix.map_apply,mat,Matrix.of_apply,coe_evalRingHom,
      Matrix.mul_apply,eval_C,aeval_C]
  | some i =>
    have ev (r : Lin3 F) : aeval t r.pol =
        (algebraMap F K r.h + algebraMap F K r.u) + 2 * algebraMap F K r.v * t +
        (algebraMap F K r.h - algebraMap F K r.u)*t^2 := by
      simp only [Lin3.pol,map_add,map_mul,map_sub,map_pow,aeval_C,aeval_X,map_ofNat]
    simp only [project,atParam,Matrix.map_apply,mat,Matrix.of_apply,
      Matrix.mul_apply,coe_evalRingHom,Lin3.eval,ev,Lin3.at3]
    simp only [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

omit [Fintype I] in
theorem projected_infinity (d : D) :
    (M.project P w).infinity d = P * (M.infinity d).map (algebraMap F K) := by
  ext r i
  cases i <;> simp [project,infinity,Matrix.mul_apply,mul_sub,Finset.sum_sub_distrib]

omit [Fintype I] in
theorem projected_measure (d : D) :
    (M.project P w).measure d = fun i => w d * algebraMap F K (M.measure d i) := by
  funext i
  cases i <;> simp [measure,project]

variable [DecidableEq D] [Fintype D]
theorem separated [CharZero K] [IsAlgClosed K]
    (card : Fintype.card I = 11)
    (hp : AlgebraicIndependent F (fun p : Fin 12 × L => P p.1 p.2))
    (hw : ∀ d, w d ≠ 0) (hne : ∀ d, M.measure d ≠ 0)
    (hr : ∀ d t, Function.Injective ((M.mat d).map (aeval (R := F) (t : K))).mulVec)
    (hi : ∀ d, Function.Injective ((M.infinity d).map (algebraMap F K)).mulVec)
    (ha : ∀ d, Function.Injective (M.atParam 1 d).mulVec)
    (hs : ∀ d e, d ≠ e → (M.atParam 1 d).mulVecLin.range ≠ (M.atParam 1 e).mulVecLin.range)
    (J : D → Fin 12 → Lin3 K) (s : K)
    (hsol : {t | (M.project P w).solution s J t}.Infinite) :
    let p := M.project P w
    ∃ (x : D → I → K) (β α k : D → K), ∀ d r,
      (J d r).h = p.B d r * β d + ∑ i, (p.A d r i).h * x d i ∧
      (J d r).u = p.B d r * α d + ∑ i, (p.A d r i).u * x d i ∧
      (J d r).v = p.B d r * k d + ∑ i, (p.A d r i).v * x d i := by
  have hc : Fintype.card (Option I) = 12 := by simp [card]
  apply (M.project P w).split J s _ _ _ hsol
  · intro d
    rw [projected_infinity]
    exact Count.at_infinity hc P hp _ (hi d)
  · intro t d e h
    rw [projected_eval,projected_eval]
    exact Count.separation_parameter hc P hp (M.mat d) (M.mat e) 1 (ha d) (ha e) (hs d e h)
      t (hr d t) (hr e t)
  · intro t d x
    rw [projected_eval,projected_measure]
    exact Count.observation_parameter hc P hp _ _ (hne d) t (w d) (hw d) (hr d t) x

#print axioms separated
end Closing.Analytic.Pencil
