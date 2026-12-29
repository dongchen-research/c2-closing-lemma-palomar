module

public import ClosingVerification.LocalComposite

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Compatibility of the smooth skew product with the local equations
at m₀ = 0. Indices in the inverse table are mark, P, switch, Q, in
that order. Chart labels are false for P and true for Q. -/
noncomputable section
open scoped ContDiff Manifold
open Set Filter Topology
namespace Closing.Local
open Global Angular

def source : Fin 4 → Bool := ![true,false,false,true]
def target : Fin 4 → Bool := ![false,false,true,true]

structure Formulas where
  rates : Rates
  B : Sample.Polar
  r : ℝ
  ξ : ℝ
  ζ : ℝ
  mark_sign : 0 < 1+ζ

namespace Formulas
variable (s : Formulas)

def step : Fin 4 → Model ≃ₘ[ℝ] Model :=
  ![s.rates.markMap s.r s.ξ s.mark_sign, s.rates.pMap, actualSwitch s.B s.r, s.rates.qMap]

/-- The four inverse base formulas, written in physical coordinates. -/
def backwards (i : Fin 4) (y : ℝ) (z : Clock) : Base :=
  ![base true ((y-1)/s.rates.σ) (s.rates.σ • z + e),
    base false (-y/s.rates.b) (flip (s.rates.σ • z)),
    base false (-6-y) (flip z + (16:ℝ) • e),
    base true (y/s.rates.σ) (rotInv (s.rates.b • z))] i

theorem compatibility (i : Fin 4) (x : Model) :
    s.backwards i (s.step i x).1.1 (s.step i x).1.2.1 = basePos (source i) x := by
  fin_cases i
  · change base true ((1+s.rates.σ*x.1.1-1)/s.rates.σ)
      (s.rates.σ • (s.rates.σ⁻¹ • (x.1.2.1-e))+e) = base true x.1.1 x.1.2.1
    simp [mul_div_cancel_left₀ _ s.rates.hσ.ne',smul_inv_smul₀ s.rates.hσ.ne']
  · change base false (-(-s.rates.b*x.1.1)/s.rates.b)
      (flip (s.rates.σ • (s.rates.σ⁻¹ • flip x.1.2.1))) = base false x.1.1 x.1.2.1
    simp [mul_div_cancel_left₀ _ s.rates.hb.ne',smul_inv_smul₀ s.rates.hσ.ne']
  · change base false (-6-(-6-x.1.1))
      (flip (flip (x.1.2.1 - (16:ℝ) • e)) + (16:ℝ) • e) = base false x.1.1 x.1.2.1
    simp
  · change base true (s.rates.σ*x.1.1/s.rates.σ)
      (rotInv (s.rates.b • (s.rates.b⁻¹ • rot x.1.2.1))) = base true x.1.1 x.1.2.1
    simp [mul_div_cancel_left₀ _ s.rates.hσ.ne',smul_inv_smul₀ s.rates.hb.ne']

/-- Remaining geometric input to the smooth realization. The inverse
base diffeomorphism and the four local fiber isotopies must be supplied
on the prescribed source sets. No global map on M is an input. -/
structure Attachment (A : Fin 4 → Set Model) where
  H : Base ≃ₘ[ℝ] Base
  compact : BaseSupport H
  p : Fin 4 → Patch
  disjoint : disjointRegions p
  inside : ∀ i x, x ∈ A i → basePos (source i) x ∈ (p i).K
  base_eq : ∀ i x, x ∈ A i →
    H (basePos (target i) (s.step i x)) = s.backwards i (s.step i x).1.1 (s.step i x).1.2.1
  fiber_eq : ∀ i x, x ∈ A i →
    (p i).φ (basePos (source i) x) 1 (fiberPos (source i) x) = fiberPos (target i) (s.step i x)

theorem attach {A : Fin 4 → Set Model} (h : s.Attachment A) :
    ∃ g : Global.Diff, Smooth g ∧
      (∀ x : M, x.1 = pole → (g : M → M) =ᶠ[𝓝 x] id) ∧
      ∀ i x, x ∈ A i → g (chart (source i) x) = chart (target i) (s.step i x) := by
  obtain ⟨g,hg,hpole,hsteps⟩ := realize h.H h.compact h.p h.disjoint
  refine ⟨g,hg,hpole,?_⟩
  intro i x hx
  have he := (hsteps i _ (h.inside i x hx)).self_of_nhds (fiberPos (source i) x)
  have hb := h.base_eq i x hx
  rw [s.compatibility] at hb
  have hi := congrArg h.H.symm hb
  rw [h.H.symm_apply_apply] at hi
  rw [← hi,h.fiber_eq i x hx] at he
  exact he

/-- The only fiber extension still needed is that of the nonlinear
shear at the switch. It has to agree with the raw shear just on the
given switch domain. -/
def patches (C₀ C₁ C₃ : Collar) (q : Patch) : Fin 4 → Patch :=
  ![s.rates.markPatch s.r s.ξ s.ζ C₀,s.rates.pPatch C₁,complete q,s.rates.qPatch C₃]

theorem patch_equations (A : Fin 4 → Set Model) (C₀ C₁ C₃ : Collar) (q : Patch)
    (h : ∀ x ∈ A 2, q.φ (basePos false x) 1 (fiberPos false x) =
      fiberPos false (shifted (Gph s.B s.r) x)) :
    ∀ i x, x ∈ A i → (s.patches C₀ C₁ C₃ q i).φ (basePos (source i) x) 1 (fiberPos (source i) x) =
      fiberPos (target i) (s.step i x) := by
  intro i x hx
  fin_cases i
  · exact s.rates.markPatch_eq s.r s.ξ s.ζ s.mark_sign C₀ (basePos true x) x
  · exact s.rates.pPatch_eq C₁ (basePos false x) x
  · exact complete_eq (Gph s.B s.r) q _ x (h x hx)
  · exact s.rates.qPatch_eq C₃ (basePos true x) x

theorem from_shear (A : Fin 4 → Set Model) (H : Base ≃ₘ[ℝ] Base) (hc : BaseSupport H)
    (C₀ C₁ C₃ : Collar) (q : Patch)
    (hd : disjointRegions (s.patches C₀ C₁ C₃ q))
    (hi : ∀ i x, x ∈ A i → basePos (source i) x ∈ (s.patches C₀ C₁ C₃ q i).K)
    (hb : ∀ i x, x ∈ A i →
      H (basePos (target i) (s.step i x)) = s.backwards i (s.step i x).1.1 (s.step i x).1.2.1)
    (h : ∀ x ∈ A 2, q.φ (basePos false x) 1 (fiberPos false x) =
      fiberPos false (shifted (Gph s.B s.r) x)) :
    ∃ g : Global.Diff, Smooth g ∧
      (∀ x : M, x.1 = pole → (g : M → M) =ᶠ[𝓝 x] id) ∧
      ∀ i x, x ∈ A i → g (chart (source i) x) = chart (target i) (s.step i x) :=
  s.attach (A := A) ⟨H,hc,_,hd,hi,hb,s.patch_equations A C₀ C₁ C₃ q h⟩

#print axioms from_shear
#print axioms compatibility
#print axioms attach
end Formulas
end Closing.Local

