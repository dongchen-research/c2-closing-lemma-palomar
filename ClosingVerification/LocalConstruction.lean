module

public import ClosingVerification.Local
public import ClosingVerification.LocalShear

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
noncomputable section
open scoped ContDiff Manifold
open Set Filter Topology
namespace Closing.Local
open Global Angular
namespace Formulas
variable (s : Formulas)
/-- The only nonlinear data here are estimates on a positively
homogeneous cutoff of the shear on the punctured cone. Its sphere
inverse and the three other fiber patches are constructed. -/
theorem from_cutoff (A : Fin 4 → Set Model) (H : Base ≃ₘ[ℝ] Base) (hc : BaseSupport H)
    (C : Fin 4 → Collar) (S : Shear)
    (hd : ∀ i j, i ≠ j → Disjoint (C i).U (C j).U)
    (hi : ∀ i x, x ∈ A i → basePos (source i) x ∈ (C i).K)
    (hb : ∀ i x, x ∈ A i →
      H (basePos (target i) (s.step i x)) = s.backwards i (s.step i x).1.1 (s.step i x).1.2.1)
    (h : ∀ x ∈ A 2, S.g (basePos false x,1) (rawBlock false x) =
      Gph s.B s.r (x.1.1,flip (x.1.2.1 - (16:ℝ) • e),x.1.2.2)) :
    ∃ g : Global.Diff, Smooth g ∧
      (∀ x : M, x.1 = pole → (g : M → M) =ᶠ[𝓝 x] id) ∧
      ∀ i x, x ∈ A i → g (chart (source i) x) = chart (target i) (s.step i x) := by
  let p := s.patches (C 0) (C 1) (C 3) (S.patch (C 2))
  have hU (i : Fin 4) : (p i).U = (C i).U := by fin_cases i <;> rfl
  have hK (i : Fin 4) : (p i).K = (C i).K := by fin_cases i <;> rfl
  apply s.from_shear A H hc (C 0) (C 1) (C 3) (S.patch (C 2)) _ _ hb
  · intro x hx
    exact S.patch_eq _ _ x (h x hx)
  · intro i j hn
    change Disjoint (p i).U (p j).U
    rw [hU,hU]
    exact hd i j hn
  · intro i x hx
    change basePos (source i) x ∈ (p i).K
    rw [hK]
    exact hi i x hx

#print axioms from_cutoff

end Formulas
end Closing.Local
