module

public import ClosingVerification.LocalBase
public import ClosingVerification.LocalGrowthBounds
public import ClosingVerification.LocalTrapping

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The same smooth extension agrees with the original map inside
the given compact box and satisfies both large-radius escape tests.
The escape radius is chosen before r and the exact agreement box. -/
noncomputable section
open Set
namespace Closing.Local.Cutoff
open Angular

def onChart (S : Shear) (y : ℝ) (z : Clock) (u : ℝ × Y) (l : Y) :=
  S.g (base false y z,1) (1,u.1,u.2,l)

theorem escaping {B : Sample.Polar} {E : Sample.OutputEquiv} {Δ τ ρ : ℝ}
    (hg : Geometric Δ τ ρ (Sample.inCoordinates B E)) (M : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ s : Formulas, s.B = B → s.r ∈ Icc (0:ℝ) (1/2) →
      ∀ (C : Collar) (A : Set Model), IsCompact A →
      (∀ x ∈ A, basePos false x ∈ C.K) →
      ∃ S : Shear, (∀ x ∈ A, S.g (basePos false x,1) (rawBlock false x) = finite s x) ∧
        ∀ (y : ℝ) (z : Clock), base false y z ∈ C.K →
          ‖y‖ ≤ M → ‖flip (z - (16:ℝ) • e)‖ ≤ M → Expansion (onChart S y z) R := by
  obtain ⟨c,hc,hc'⟩ := Gph_lower hg
  obtain ⟨L,hL,hL'⟩ := Gph_diff B M
  obtain ⟨N,hN,hn⟩ := cone_norm
  obtain ⟨R,hR,hr⟩ := cone_escape hc hL.le hN
  refine ⟨R,hR,?_⟩
  intro s hs hr' C A ha hi
  obtain ⟨d,_,hb⟩ := bound ha
  let D := max R d
  have hD : 1 ≤ D := hR.trans (le_max_left _ _)
  obtain ⟨S,β,t,ht,hβ,he⟩ := build s C hD
  have hti : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  refine ⟨S,?_,?_⟩
  · intro x hx
    have hb' := (hb x hx t hti).trans (le_max_right R d)
    rw [he,scaled,candidate,cone_eq hD _ _ _ _ rfl hb']
    exact front_eq s x t (hβ _ (hi _ hx))
  intro y z hk hy hz u l hu hl
  let x : Model := ((y,z,u),l)
  have hm : onChart S y z u l = S.g (basePos false x,1) (rawBlock false x) := rfl
  rw [hm,he,interpolation s D t x (hβ _ hk)]
  obtain ⟨h₁,h₂⟩ := hn t hti u.1 u.2 l (hR.trans hu) hl
  apply hr _ _ _ _ hu h₁ h₂ (le_max_left _ _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)
  · unfold quadratic
    rw [hs]
    exact hc' _ hr' u
  · unfold finite quadratic
    rw [hs]
    exact hL' _ hr' y hy _ hz u

#print axioms escaping
end Closing.Local.Cutoff

