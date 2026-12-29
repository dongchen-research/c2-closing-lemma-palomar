module

public import Separate

@[expose] public section
/-! Connect the conic calculation to the individual clock coefficients. -/
namespace Closing.Analytic.Pencil
noncomputable section
open Matrix Polynomial
variable {K D I R : Type*} [Field K] (p : Pencil D I R K)

def atClock (h u v : K) (d : D) : Matrix R (Option I) K :=
  Matrix.of fun r j => j.elim (p.B d r) (fun i => (p.A d r i).at3 h u v)

theorem param_eq (t : K) (d : D) :
    p.atParam t d = p.atClock (1+t^2) (1-t^2) (2*t) d := by
  ext r i
  cases i <;> simp [atParam,atClock,mat,Lin3.eval]

variable [Fintype D] [DecidableEq D] [Fintype I]
theorem solution_of_clock (J : D → R → Lin3 K) (s t : K)
    (x : D → Option I → K)
    (hm : ∑ d, p.measure d ⬝ᵥ x d = s)
    (hc : ∀ d, p.atClock (1+t^2) (1-t^2) (2*t) d *ᵥ x d =
      fun r => (J d r).at3 (1+t^2) (1-t^2) (2*t)) :
    p.solution s J t := by
  refine ⟨fun j => x j.1 j.2,?_⟩
  rw [system_eval]
  funext r
  rcases r with _|⟨d,r⟩
  · simpa [mulVec,dotProduct,stack,Fintype.sum_prod_type,rhs] using hm
  · have h := congrFun (hc d) r
    rw [← param_eq] at h
    simpa [mulVec,dotProduct,stack,Fintype.sum_prod_type,ite_mul,rhs,Lin3.eval,atParam] using h

omit [Fintype D] [DecidableEq D] in
theorem assemble (J : D → R → Lin3 K) (x : D → I → K) (β α k : D → K)
    (H : ∀ d r,
      (J d r).h = p.B d r * β d + ∑ i, (p.A d r i).h * x d i ∧
      (J d r).u = p.B d r * α d + ∑ i, (p.A d r i).u * x d i ∧
      (J d r).v = p.B d r * k d + ∑ i, (p.A d r i).v * x d i) (d : D) (h u v : K) :
    p.atClock h u v d *ᵥ (Option.elim · (h*β d+u*α d+v*k d) (x d)) =
      fun r => (J d r).at3 h u v := by
  funext r
  obtain ⟨e₁,e₂,e₃⟩ := H d r
  simp only [mulVec,dotProduct,Fintype.sum_option,atClock,Matrix.of_apply,
    Option.elim_none,Option.elim_some,Lin3.at3,e₁,e₂,e₃,add_mul,Finset.sum_add_distrib,
    Finset.sum_mul]
  simp only [mul_right_comm _ (x d _) _]
  ring
end
end Closing.Analytic.Pencil

namespace Closing.Analytic.Pencil
noncomputable section
open Matrix Polynomial
variable {F K D I L : Type*} [Field F] [Field K] [Algebra F K]
  [Fintype L] (M : Pencil D I L F) (P : Matrix (Fin 12) L K) (w : D → K)

theorem projected_clock (d : D) (h u v : K) :
    (M.project P w).atClock h u v d =
        P * Matrix.of (fun j (i : Option I) => i.elim (algebraMap F K (M.B d j)) fun l =>
          algebraMap F K (M.A d j l).h * h + algebraMap F K (M.A d j l).u * u +
            algebraMap F K (M.A d j l).v * v) := by
  ext r i
  cases i with
  | none => simp [project,atClock,Matrix.mul_apply]
  | some i =>
    simp only [project,atClock,Matrix.of_apply,Option.elim_some,Matrix.mul_apply,Lin3.at3,
      Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

variable [DecidableEq D] [Fintype D] [Fintype I] [CharZero K] [IsAlgClosed K]
theorem separation_conclusion
    (card : Fintype.card I = 11)
    (hp : AlgebraicIndependent F (fun p : Fin 12 × L => P p.1 p.2))
    (hw : ∀ d, w d ≠ 0) (hne : ∀ d, M.measure d ≠ 0)
    (hr : ∀ d t, Function.Injective ((M.mat d).map (aeval (R := F) (t : K))).mulVec)
    (hi : ∀ d, Function.Injective ((M.infinity d).map (algebraMap F K)).mulVec)
    (ha : ∀ d, Function.Injective (M.atParam 1 d).mulVec)
    (hs : ∀ d e, d ≠ e → (M.atParam 1 d).mulVecLin.range ≠ (M.atParam 1 e).mulVecLin.range)
    (J : D → Fin 12 → Lin3 K) (s : K)
    (T : Set K) (ht : T.Infinite)
    (sol : ∀ t ∈ T, ∃ (x : D → Option I → K),
      (∑ d, w d * ((fun i => algebraMap F K (M.measure d i)) ⬝ᵥ x d)) = s ∧
      ∀ d, (M.project P w).atClock (1+t^2) (1-t^2) (2*t) d *ᵥ x d =
        fun r => (J d r).at3 (1+t^2) (1-t^2) (2*t)) :
    ∃ (x : D → I → K) (β α k : D → K), ∀ d h u v,
      (M.project P w).atClock h u v d *ᵥ (Option.elim · (h*β d+u*α d+v*k d) (x d)) =
        fun r => (J d r).at3 h u v := by
  have hsol : {t | (M.project P w).solution s J t}.Infinite := by
    apply ht.mono
    intro t h
    obtain ⟨x,hm,hc⟩ := sol t h
    apply solution_of_clock _ _ _ _ x _ hc
    rw [←hm]
    apply Finset.sum_congr rfl
    intro d _
    rw [projected_measure]
    simp only [dotProduct,Finset.mul_sum,mul_assoc]
  obtain ⟨x,β,α,k,h⟩ := M.separated P w card hp hw hne hr hi ha hs J s hsol
  exact ⟨x,β,α,k,assemble _ J x β α k h⟩

#print axioms separation_conclusion
end
end Closing.Analytic.Pencil
