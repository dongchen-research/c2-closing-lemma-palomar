module

public import ClosingVerification.LocalScaled
public import ClosingVerification.LocalGrowth
public import ClosingVerification.Stage

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! On a bounded switch domain the prescribed formula is exact.
The interpolated formula also records the term needed at large radii. -/
noncomputable section
open scoped ContDiff Manifold
open Function Set Filter Topology
namespace Closing.Local
open Angular Global
namespace Cutoff

def plane (x : Model) := flip (x.1.2.1 - (16:ℝ) • e)
def finite (s : Formulas) (x : Model) := Gph s.B s.r (x.1.1,plane x,x.1.2.2)
def quadratic (s : Formulas) (x : Model) := Gph s.B s.r (0,0,x.1.2.2)

theorem rim_eq (s : Formulas) {β : Param → ℝ} (D : ℝ) (x : Model) (τ n : ℝ)
    (hb : β (basePos false x,1) = 1) :
    n • rim s β D (basePos false x,1) (n⁻¹ • scale τ (rawBlock false x)) =
      (D/n) • quadratic s x := by
  have hh := Gph_smul s.B s.r n⁻¹ (0,0,x.1.2.2)
  simp only [Prod.smul_mk,smul_zero] at hh
  simp only [rim,Prod.smul_snd,Prod.smul_fst,scale,rawBlock,Bool.false_eq_true,ite_false,hb,one_mul]
  change n • D • Gph s.B s.r (0,0,n⁻¹ • x.1.2.2) = _
  rw [hh,smul_smul,smul_smul]
  unfold quadratic
  by_cases hn : n = 0
  · simp [hn]
  congr 1
  field_simp

theorem interpolation (s : Formulas) {β : Param → ℝ} (D τ : ℝ) (x : Model)
    (hb : β (basePos false x,1) = 1) :
    let a := scale τ (rawBlock false x)
    let w := coneWeight D a
    scaled (candidate s β D) τ (basePos false x,1) (rawBlock false x) =
      w • finite s x + (1-w) • ((D/‖pack a‖) • quadratic s x) := by
  dsimp only
  unfold scaled candidate cone
  rw [show (scale τ (rawBlock false x)).1 = 1 from rfl,inv_one,one_smul,one_smul,
    front_eq _ _ _ hb,rim_eq _ _ _ _ _ hb]
  rfl

end Cutoff

namespace Formulas
variable (s : Formulas)
def baseTable (A : Fin 4 → Set Model) (H : Base ≃ₘ[ℝ] Base) :=
  ∀ i x, x ∈ A i →
    H (basePos (target i) (s.step i x)) = s.backwards i (s.step i x).1.1 (s.step i x).1.2.1

/-- No fiber patches or isotopies are assumed. The remaining input
is a base map with four disjoint collars and a compact switch domain. -/
theorem from_base (A : Fin 4 → Set Model) (H : Base ≃ₘ[ℝ] Base) (hc : BaseSupport H)
    (C : Fin 4 → Collar) (hd : ∀ i j, i ≠ j → Disjoint (C i).U (C j).U)
    (hi : ∀ i x, x ∈ A i → basePos (source i) x ∈ (C i).K)
    (hb : s.baseTable A H) (ha : IsCompact (A 2)) :
    ∃ g : Global.Diff, Smooth g ∧
      (∀ x : M, x.1 = pole → (g : M → M) =ᶠ[𝓝 x] id) ∧
      ∀ i x, x ∈ A i → g (chart (source i) x) = chart (target i) (s.step i x) := by
  obtain ⟨S,hs⟩ := Cutoff.constructed s (C 2) ha (hi 2)
  exact s.from_cutoff A H hc C S hd hi hb hs

#print axioms from_base
end Formulas
#print axioms Cutoff.interpolation
end Closing.Local

