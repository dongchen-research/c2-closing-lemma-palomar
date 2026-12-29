module

public import ClosingVerification.Response
public import ClosingVerification.FiniteTest
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic.FinCases

@[expose] public section
/-!
# Linking Proposition 2.2(3) and Lemma 7.1

The three coefficient functions include the minus sign in the definition
of the switch error. Continuity is obtained from the contact coordinates
and the rows of the solves. Only injectivity and disjointness are needed
for the inclusion of the chosen complement of the translations.
-/

noncomputable section
namespace Closing.Angular.System

variable (D : System)

def polarCLM : V →L[ℝ] V →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := Y)).toLinearMap.comp D.B)

theorem derivative (hs : ∀ x y, D.B x y = D.B y x) (p : V) :
    HasFDerivAt D.G (LinearMap.toContinuousLinearMap (D.B p)) p := by
  have hid := hasFDerivAt_id (𝕜 := ℝ) p
  have hd := (D.polarCLM.hasFDerivAt_of_bilinear hid hid).const_smul ((2 : ℝ)⁻¹)
  have he : (2 : ℝ)⁻¹ •
      (D.polarCLM.precompR V p (ContinuousLinearMap.id ℝ V) +
      D.polarCLM.precompL V (ContinuousLinearMap.id ℝ V) p) =
      LinearMap.toContinuousLinearMap (D.B p) := by
    apply ContinuousLinearMap.ext
    intro v
    funext j
    change (2 : ℝ)⁻¹ * (D.B p v j + D.B v p j) = D.B p v j
    rw [hs v p]
    ring
  rw [← he]
  exact hd

theorem radial_continuous : Continuous D.radial := by
  have h : Continuous (fun p : V => ((0 : ℝ), p.2.1, (0 : U))) :=
    continuous_const.prodMk (continuous_snd.fst.prodMk continuous_const)
  exact D.polarCLM.continuous.clm_apply h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {Z : Type} [TopologicalSpace Z] (param : Z → Direction)

structure Regular : Prop where
  coord : ∀ d e, Continuous (fun z => D.A d e (param z))
  rows : ∀ d e y, Continuous (fun z => D.L d e (param z) y)

theorem response_cont (hr : D.Regular param) (F : V → Y) (hf : Continuous F) :
    Continuous (fun z => D.response F (param z)) := by
  change Continuous (fun z => ∑ e, D.w e * ∑ d, D.L d e (param z) (F (D.A d e (param z))))
  refine continuous_finsetSum (f := fun e z => D.w e *
    ∑ d, D.L d e (param z) (F (D.A d e (param z)))) Finset.univ fun e _ => ?_
  refine Continuous.mul (show Continuous (fun _ : Z => D.w e) from continuous_const) ?_
  refine continuous_finsetSum (f := fun d z => D.L d e (param z) (F (D.A d e (param z))))
    Finset.univ fun d _ => ?_
  have hl : Continuous (fun z => LinearMap.toContinuousLinearMap (D.L d e (param z))) :=
    continuous_clm_apply.mpr (hr.rows d e)
  exact hl.clm_apply (hf.comp (hr.coord d e))


def constErrors : Y →ₗ[ℝ] (V → Y) where
  toFun μ _ := μ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def linErrors (ι : E →ₗ[ℝ] ErrorMap) : E →ₗ[ℝ] (V → Y) where
  toFun u := ι u
  map_add' a b := by rw [map_add]; rfl
  map_smul' c u := by rw [map_smul]; rfl

def coefficient (F : E →ₗ[ℝ] (V → Y)) (z : Z) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (-(LinearMap.proj (param z)).comp (D.response.comp F))

theorem coeff_cont (hr : D.Regular param) (F : E →ₗ[ℝ] (V → Y)) (hf : ∀ u, Continuous (F u)) :
    Continuous (D.coefficient param F) := by
  exact continuous_clm_apply.mpr (fun u => (D.response_cont param hr _ (hf u)).neg)

def phaseResponse (hr : D.Regular param) (ι : E →ₗ[ℝ] ErrorMap) :
    Closing.Phase.Response Y E Z where
  constant := D.coefficient param constErrors
  linear := D.coefficient param (linErrors ι)
  radial z := -D.response D.radial (param z)
  const_cont := D.coeff_cont param hr _ (fun _ => continuous_const)
  lin_cont := D.coeff_cont param hr _ (fun u => (ι u).continuous_of_finiteDimensional)
  rad_cont := (D.response_cont param hr _ D.radial_continuous).neg

/-- The usual angle in turns, viewed in real two-dimensional coordinates. -/
def coordinates (c : Circle) : Direction := by
  refine ⟨fun i => if i = 0 then (c : ℂ).re else (c : ℂ).im, ?_⟩
  change (c : ℂ).re ^ 2 + (c : ℂ).im ^ 2 = 1
  rw [pow_two, pow_two, ← Complex.normSq_apply, Circle.normSq_coe]

def angles (a : Closing.Rotation.Direction) : Direction :=
  coordinates (AddCircle.homeomorphCircle one_ne_zero a)

theorem angles_surjective : Function.Surjective angles := by
  intro z
  let v : ℂ := ⟨z.val 0, z.val 1⟩
  have hv : ‖v‖ = 1 := by
    have sq : ‖v‖ ^ 2 = 1 := by
      rw [Complex.sq_norm]
      change Complex.normSq (⟨z.val 0, z.val 1⟩ : ℂ) = 1
      rw [Complex.normSq_mk, ← pow_two, ← pow_two]
      exact z.property
    nlinarith [norm_nonneg v]
  let c : Circle := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  obtain ⟨a, ha⟩ := (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).surjective c
  refine ⟨a, ?_⟩
  unfold angles
  rw [ha]
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem angles_continuous : Continuous angles := by
  have h : Continuous (fun a : Closing.Rotation.Direction =>
      (AddCircle.homeomorphCircle one_ne_zero a : ℂ)) :=
    continuous_subtypeVal.comp (AddCircle.homeomorphCircle one_ne_zero).continuous
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_re.comp h
  · exact Complex.continuous_im.comp h

#print axioms derivative
end Closing.Angular.System
