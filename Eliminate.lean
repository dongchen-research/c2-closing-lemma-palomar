module

public import FamilyRanks
public import Bridge

@[expose] public section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic Closing.Analytic.Polar Matrix
noncomputable section
variable {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero K]
  (A : Family ContactId F) (P : Matrix (Fin 12) (Fin 22) K)

structure Common (A : Family ContactId F) : Prop where
  hδ : (A.p (.o,.a)).δ ≠ 0
  hd : ∀ i, (A.p i).δ = (A.p (.o,.a)).δ
  hn : ∀ i, (A.p i).ν = (A.p (.o,.a)).ν
  hc : ∀ i, (A.p i).c = (A.p (.o,i.2)).c
  he : ∀ i, (A.p i).d = (A.p (.o,i.2)).d
  hr : ∀ i, A.r i = (if i.1 = .y then 0 else 1)
  hs : ∀ i, A.s i = (if i.1 = .o then 0 else 1)

def mass {D : Type} (A : Family D F) (d : D) := (A.p d).c + (A.p d).d

theorem modes_zero
    (hp : AlgebraicIndependent F (fun i : Fin 12 × Fin 22 => P i.1 i.2))
    (hc : Common A) (x : ContactId → Lift K) (k : ContactId → K)
    (α β : Fin 12 → K)
    (H : ∀ d, α + mass (A.extend K) d • β =
      project12 P ((A.extend K).deriv d 0 0 1 (x d)) +
        k d • project12 P ((A.extend K).col d)) : ∀ d, k d = 0 := by
  rintro ⟨l,e⟩
  have hδ : (A.p (.o,e)).δ ≠ 0 := by rw [hc.hd]; exact hc.hδ
  have He (l : Label) := H (l,e)
  have eq (l : Label) : mass (A.extend K) (l,e) = mass (A.extend K) (.o,e) := by
    simp only [mass,Family.extend,extendContact,hc.hc (l,e),hc.he (l,e)]
  have he₀ := He .o
  have he₁ := He .x
  have he₂ := He .y
  rw [eq] at he₁ he₂
  have all := concrete_eliminate P hp A.g A.f A.b A.c A.a₀ A.a₁ A.a₂ 1
    (A.p (.o,e)) (A.p (.x,e)) (A.p (.y,e)) (by norm_num) hδ one_ne_zero
    ((hc.hd _).trans (hc.hd _).symm) ((hc.hd _).trans (hc.hd _).symm)
    ((hc.hn _).trans (hc.hn _).symm) ((hc.hn _).trans (hc.hn _).symm)
    (x (.o,e)) (x (.x,e)) (x (.y,e)) (k (.o,e)) (k (.x,e)) (k (.y,e))
    (α + mass (A.extend K) (.o,e) • β)
  dsimp only [Family.col,Family.extend,Family.deriv] at he₀ he₁ he₂ all
  simp [hc.hr,hc.hs] at he₀ he₁ he₂ all
  specialize all he₀ he₁ he₂
  cases l
  · exact all.1
  · exact all.2.1
  · exact all.2.2

theorem affine_from_rows
    (hp : AlgebraicIndependent F (fun i : Fin 12 × Fin 22 => P i.1 i.2))
    (hc : Common A) (x : ContactId → Lift K)
    (hne : mass (A.extend K) (.o,.b) ≠ mass (A.extend K) (.o,.a))
    (α β : Fin 12 → K)
    (H : ∀ d, α + mass (A.extend K) d • β =
      project12 P ((A.extend K).deriv d 0 0 1 (x d))) :
    let E := A.extend K
    ∃ a z : Four K, ∀ i, four (E.p (.o,.a)).δ E.a₁ E.a₂ (mass E i) (x i) =
      a + mass E i • z := by
  have hm : mass A (.o,.b) ≠ mass A (.o,.a) := by
    intro e
    apply hne
    simpa only [mass,Family.extend,extendContact,map_add] using congrArg (algebraMap F K) e
  exact concrete_affine P hp A.g A.f A.b A.c A.a₀ A.a₁ A.a₂ _ _ (by norm_num) hc.hδ
    A.p x hc.hd hc.hn (.o,.a) (.o,.b) hm α β (fun d => (H d).symm)

theorem conic_to_rows [IsAlgClosed K]
    (hp : AlgebraicIndependent F (fun i : Fin 12 × Fin 22 => P i.1 i.2))
    (hc : Common A) (w : ContactId → K) (hw : ∀ d, w d ≠ 0)
    (R : A.Ranks K) (htan : (A.extend K).Tangential)
    (J : ContactId → Fin 12 → Lin3 K) (s : K)
    (ht : {t | (A.extend K).Represents w J s t P}.Infinite)
    (hne : mass (A.extend K) (.o,.b) ≠ mass (A.extend K) (.o,.a))
    (α β : Fin 12 → K) (ha : ∀ d, (fun r => (J d r).v) = α + mass (A.extend K) d • β) :
    let E := A.extend K
    ∃ (x : ContactId → Lift K) (a z : Four K),
      (∀ i, four (E.p (.o,.a)).δ E.a₁ E.a₂ (mass E i) (x i) = a + mass E i • z) ∧
      ∀ d h u v, (fun r => (J d r).at3 h u v) =
        project12 P (E.deriv d h u v (x d)) := by
  obtain ⟨x,k,H⟩ := A.contact_translations P w hp hw R htan J s ht
  have hz := modes_zero A P hp hc x k α β (by
    intro d
    rw [←ha]
    simpa only [Lin3.at3,mul_zero,mul_one,zero_add,one_mul] using H d 0 0 1)
  simp only [hz,mul_zero,zero_smul,add_zero] at H
  obtain ⟨a,z,e⟩ := affine_from_rows A P hp hc x hne α β (by
    intro d
    rw [←ha]
    simpa only [Lin3.at3,mul_zero,mul_one,zero_add] using H d 0 0 1)
  exact ⟨x,a,z,e,H⟩
#print axioms conic_to_rows
end
end C2.Transfer
