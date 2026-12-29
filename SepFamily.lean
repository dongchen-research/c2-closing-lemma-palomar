module

public import Family
public import Assemble

@[expose] public section
/-! Partial derivatives of the 22 quadrics and the response on the conic. -/
namespace Closing.Analytic.Polar.Family
noncomputable section
open Matrix Polynomial
variable {D F K : Type} [Field F] [Field K] [Algebra F K] (A : Family D F)
  (P : Matrix (Fin 12) (Fin 22) K) (w : D → K)

theorem projected (d : D) (h u v : K) (x : Option (Fin 11) → K) :
    (A.pencil.project P w).atClock h u v d *ᵥ x =
       project12 P ((A.extend K).red d h u v x) := by
  have he : (A.pencil.project P w).atClock h u v d = P * (A.extend K).mat d h u v := by
    rw [Pencil.projected_clock]
    congr 1
    ext r i
    cases i with
    | none => rw [mat_none,extend_B]; rfl
    | some i => rw [mat_some,extend_A]; rfl
  rw [he,←mulVec_mulVec,mat_mulVec]
  rfl

def deriv (d : D) (h u v : F) (x : Lift F) :=
    derivative (A.p d) A.g A.f A.b A.c A.a₀ A.a₁ A.a₂ h u v x
def col (d : D) := mode (A.p d) A.g A.f A.b A.c A.a₀ A.a₁ A.a₂ (A.r d) (A.s d)

def Tangential : Prop := ∀ d h u v x a b,
    A.deriv d h u v (coords (A.r d) (A.s d) x a b) =
    A.red d h u v (Option.elim · (h*b-u*a) x)

theorem tangent_of_shape (τ : F) (sh : ∀ d, Shape (A.p d) A.g A.f τ)
    (hr : ∀ d, A.r d = (sh d).r) (hs : ∀ d, A.s d = (sh d).s) : A.Tangential := by
  intro d h u v x a b
  unfold deriv red
  rw [hr,hs]
  exact derivative_coords _ _ _ _ _ (sh d) _ _ _ _ _ _ _ _ _

theorem unreduce (ht : A.Tangential) (d : D) (x : Fin 11 → F) (β α k h u v : F) :
    A.red d h u v (Option.elim · (h*β+u*α+v*k) x) =
      A.deriv d h u v (coords (A.r d) (A.s d) x (-α) β) + (v*k) • A.col d := by
  rw [ht d,show h*β-u*(-α) = h*β+u*α by ring]
  unfold red col
  rw [reduced_apply,reduced_apply]
  simp only [Option.elim_none,add_smul,add_assoc]
  rfl

variable [DecidableEq D] [Fintype D] [CharZero K] [IsAlgClosed K]
structure Ranks (A : Family D F) (K : Type) [Field K] [Algebra F K] : Prop where
  hne : ∀ d, A.pencil.measure d ≠ 0
  hr : ∀ d t, Function.Injective ((A.pencil.mat d).map (aeval (R := F) (t : K))).mulVec
  hi : ∀ d, Function.Injective ((A.pencil.infinity d).map (algebraMap F K)).mulVec
  ha : ∀ d, Function.Injective (A.pencil.atParam 1 d).mulVec
  hs : ∀ d e, d ≠ e → (A.pencil.atParam 1 d).mulVecLin.range ≠ (A.pencil.atParam 1 e).mulVecLin.range

def Represents (w : D → F) (J : D → Fin 12 → Lin3 F) (s t : F)
    (Q : Matrix (Fin 12) (Fin 22) F) : Prop :=
  ∃ (x : D → Option (Fin 11) → F),
    (∑ d, w d * (A.pencil.measure d ⬝ᵥ x d)) = s ∧
    ∀ d, project12 Q (A.red d (1+t^2) (1-t^2) (2*t) (x d)) =
      fun r => (J d r).at3 (1+t^2) (1-t^2) (2*t)

theorem contact_translations (hp : AlgebraicIndependent F (fun p : Fin 12 × Fin 22 => P p.1 p.2))
    (hw : ∀ d, w d ≠ 0) (R : A.Ranks K) (htan : (A.extend K).Tangential)
    (J : D → Fin 12 → Lin3 K) (s : K)
    (ht : {t | (A.extend K).Represents w J s t P}.Infinite) :
    ∃ (x : D → Lift K) (k : D → K), ∀ d h u v,
      (fun r => (J d r).at3 h u v) = project12 P ((A.extend K).deriv d h u v (x d)) +
        (v*k d) • project12 P ((A.extend K).col d) := by
  obtain ⟨x,β,α,k,H⟩ := A.pencil.separation_conclusion P w (Fintype.card_fin 11)
    hp hw R.hne R.hr R.hi R.ha R.hs J s _ ht (by
      intro t h
      obtain ⟨x,hm,hc⟩ := h
      refine ⟨x,?_,fun d => by rw [projected]; exact hc d⟩
      rw [←hm]
      apply Finset.sum_congr rfl
      intro d _
      have e : (fun i => algebraMap F K (A.pencil.measure d i)) = (A.extend K).pencil.measure d := by
        funext i; cases i with
        | none => exact map_zero _
        | some => rfl
      rw [e])
  refine ⟨fun d => coords ((A.extend K).r d) ((A.extend K).s d) (x d) (-α d) (β d),k,?_⟩
  intro d h u v
  rw [← H d h u v,projected,unreduce _ htan,map_add,map_smul]
#print axioms contact_translations
end
end Closing.Analytic.Polar.Family
