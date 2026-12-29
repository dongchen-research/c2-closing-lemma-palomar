module

public import JournalV3

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Positivity

/-!
# A counterexample to the C² closing lemma

Dong Chen, hexagon:2612.11525. Both results concern unrestricted perturbations
of a diffeomorphism of the same compact manifold. The second statement includes
the first to bind the measure to exactly the same map and open set.
-/

@[expose] public noncomputable section
open Filter Topology Function MeasureTheory Set
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace
namespace ClosingClaim
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

/-- Euclidean n-space with its standard real inner product. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unit n-sphere. -/
abbrev Sphere (n : ℕ) := Metric.sphere (0 : E (n+1)) 1

/-- The compact product manifold S³ × S²⁵. -/
abbrev M := ↥(Sphere 3) × ↥(Sphere 25)

/-- Ambient space for differentiating extensions of the maps. -/
abbrev A := E 4 × E 26

/-- Coordinates on the product manifold. -/
abbrev X := E 3 × E 25

/-- Smooth product model, using Mathlib's stereographic charts. -/
abbrev model := 𝓘(ℝ,E 3).prod 𝓘(ℝ,E 25)

/-- All C² diffeomorphisms with C² inverse. -/
abbrev D := Diffeomorph model model M M 2

/-- Atlas of the product of the two unit spheres. -/
def charts : Set (OpenPartialHomeomorph M X) := atlas (ModelProd (E 3) (E 25)) M

/-- Domain of the coordinate expression d ∘ g ∘ c⁻¹. -/
def domain (c d : OpenPartialHomeomorph M X) (g : M → M) :=
  {z | z ∈ c.target ∧ g (c.symm z) ∈ d.source}

/-- Value and first two derivatives in coordinates. -/
def jet (h : X → X) (z : X) :=
  (h z, fderiv ℝ h z, fderiv ℝ (fderiv ℝ h) z)

/-- Compact-open C² topology. A subbasic test fixes charts, a compact K in
the source coordinates and an open set W of jets. It requires the coordinate
expression to be defined on all of K with all its jets in W. -/
@[instance_reducible] def c2 : TopologicalSpace D :=
  TopologicalSpace.generateFrom {U | ∃ (i : charts × charts) (K : Set X)
    (W : Set (X × (X →L[ℝ] X) × (X →L[ℝ] X →L[ℝ] X))),
    IsCompact K ∧ IsOpen W ∧ U = {g : D |
      K ⊆ domain i.1.val i.2.val g ∧
      MapsTo (jet (i.2.val ∘ (g : M → M) ∘ i.1.val.symm)) K W}}

local instance : TopologicalSpace D := c2
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

/-- Smoothness in both directions, recurrence at x, and one open set O
containing x that is free of periodic points for every map in V. -/
def Main (f : D) (x : M) (O : Set M) (V : Set D) : Prop :=
  ContMDiff model model ∞ (f : M → M) ∧ ContMDiff model model ∞ (f.symm : M → M) ∧
  (∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (fun i => f^[n i] x) atTop (𝓝 x)) ∧
  IsOpen O ∧ x ∈ O ∧ @IsOpen D c2 V ∧ f ∈ V ∧
  ∀ g ∈ V, ∀ y ∈ O, ∀ n : ℕ, 0 < n → g^[n] y ≠ y

/-- Theorem 1.1. A recurrent point with robust exclusion of periodic points. -/
theorem theorem_1_1 : ∃ f x O V, Main f x O V := by
  exact JournalV3.theorem_1_1

/-- The point may move as the diffeomorphism varies in the C² topology. -/
def NoApproximation (f : D) (y : M) : Prop :=
  ¬ ∃ (g : ℕ → D) (p : ℕ → M),
    Tendsto g atTop (@nhds D c2 f) ∧ Tendsto p atTop (𝓝 y) ∧
    ∀ i, ∃ n : ℕ, 0 < n ∧ (g i)^[n] (p i) = p i

/-- Product embedding in the ambient vector space. -/
def embed (x : M) : A := (x.1.val,x.2.val)

/-- Radial retraction. The value at zero is immaterial near the sphere. -/
def unit (n : ℕ) (x : E (n+1)) : ↥(Sphere n) :=
  if h : x = 0 then
    ⟨EuclideanSpace.single 0 1,by simp [Sphere]⟩
  else
    ⟨‖x‖⁻¹ • x,by
      rw [Sphere,Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

/-- Extend using the product of the radial retractions. -/
def radial (g : M → M) (x : A) : A := embed (g (unit 3 x.1,unit 25 x.2))

/-- Tangent space at x, identified with the product of the orthogonal complements. -/
abbrev T (x : M) : Submodule ℝ A :=
  (ℝ ∙ x.1.val)ᗮ.prod (ℝ ∙ x.2.val)ᗮ

/-- Norm of the derivative of the nth iterate on an actual tangent vector. -/
def L (f : M → M) (x : M) (v : T x) (n : ℕ) : ℝ :=
  ‖fderiv ℝ (radial (f^[n])) (embed x) (v : A)‖

/-- Exponential growth rate along positive integer times tending to infinity. -/
def Limit (w : ℕ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun n : ℕ => Real.log (w n) / n) atTop (𝓝 a)

/-- A basis realizes the forward maximum and backward negative minimum
among nonzero components of every nonzero tangent vector. Each exponent
has the multiplicity given by the dimension of its two-sided rate space. -/
def RatesAt (f : D) (x : M) (χ : Fin 28 → ℝ) : Prop :=
  (∃ b : Module.Basis (Fin 28) ℝ (T x), ∀ v : T x, v ≠ 0 →
    ((∀ n, 0 < L f x v n) ∧ ∃ i, b.repr v i ≠ 0 ∧
      (∀ k, b.repr v k ≠ 0 → χ k ≤ χ i) ∧ Limit (L f x v) (χ i)) ∧
    ((∀ n, 0 < L f.symm x v n) ∧ ∃ j, b.repr v j ≠ 0 ∧
      (∀ k, b.repr v k ≠ 0 → χ j ≤ χ k) ∧ Limit (L f.symm x v) (-χ j))) ∧
  ∃ E : ℝ → Submodule ℝ (T x), Module.finrank ℝ (E 0) = 1 ∧
    ∀ a, Module.finrank ℝ (E a) = (Finset.univ.filter fun i => χ i = a).card ∧
      ∀ v : T x, v ≠ 0 → (v ∈ E a ↔ Limit (L f x v) a ∧ Limit (L f.symm x v) (-a))

/-- The signed counts include multiplicities. -/
def Counts (χ : Fin 28 → ℝ) : Prop :=
  (Finset.univ.filter (fun i => χ i < 0)).card = 13 ∧
  (Finset.univ.filter (fun i => χ i = 0)).card = 1 ∧
  (Finset.univ.filter (fun i => 0 < χ i)).card = 14

/-- Corollary 1.2 together with Theorem 1.1. One ergodic invariant Borel
probability charges O with mass at least 3/14. Almost every point fails
periodic approximation and has the stated common Lyapunov spectrum. -/
theorem theorem_1_1_and_corollary_1_2 :
    ∃ (f : D) (x : M) (O : Set M) (V : Set D)
      (ν : ProbabilityMeasure M) (χ : Fin 28 → ℝ),
      Main f x O V ∧
      MeasurePreserving (f : M → M) (ν : Measure M) ν ∧
      Ergodic (f : M → M) (ν : Measure M) ∧
      ENNReal.ofReal ((3 : ℝ) / 14) ≤ (ν : Measure M) O ∧
      Counts χ ∧ ∀ᵐ y ∂(ν : Measure M),
        NoApproximation f y ∧ RatesAt f y χ := by
  exact JournalV3.theorem_1_1_and_corollary_1_2

#print axioms theorem_1_1
#print axioms theorem_1_1_and_corollary_1_2
end ClosingClaim
