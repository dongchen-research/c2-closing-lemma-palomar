module

public import ClosingVerification.ResponsePhase
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section
/-!
# Constructing the contact rows in Proposition 2.2(3)

Rank twelve makes the kernel of the partial derivative one-dimensional.
A nonzero tangent on which the prescribed form vanishes therefore suffices
for the row solve. For continuity, freeze a right inverse at each base point
and use continuity of inversion on the open set of invertible operators.
There is no assumption of a continuously chosen tangent or right inverse.
-/
noncomputable section
namespace Closing.Angular
open Module Filter Topology

namespace Row

/-- The prescribed form kills the whole kernel if it kills one nonzero tangent. -/
theorem kernel_le (J : U →ₗ[ℝ] Y) (target : U →ₗ[ℝ] ℝ)
    (hs : Function.Surjective J) (ht : ∃ v, v ≠ 0 ∧ J v = 0 ∧ target v = 0) :
    LinearMap.ker J ≤ LinearMap.ker target := by
  obtain ⟨v, hv, hj, hl⟩ := ht
  have he : Submodule.span ℝ {v} = LinearMap.ker J := by
    refine Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr hj)) ?_
    rw [finrank_span_singleton hv]
    have hd := J.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hd
    simp only [finrank_pi, Fintype.card_fin] at hd ⊢
    omega
  rw [← he]
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr hl)

def solve (J : U →ₗ[ℝ] Y) (target : U →ₗ[ℝ] ℝ)
    (hs : Function.Surjective J) (ht : ∃ v, v ≠ 0 ∧ J v = 0 ∧ target v = 0) :
    Y →ₗ[ℝ] ℝ :=
  LinearMap.liftOfSurjective hs ⟨target, kernel_le J target hs ht⟩

theorem solve_apply (J : U →ₗ[ℝ] Y) (target : U →ₗ[ℝ] ℝ)
    (hs : Function.Surjective J) (ht : ∃ v, v ≠ 0 ∧ J v = 0 ∧ target v = 0) (u : U) :
    solve J target hs ht (J u) = target u :=
  LinearMap.equivOfSurjective_apply hs (kernel_le J target hs ht)

theorem unique (J : U →ₗ[ℝ] Y) (target : U →ₗ[ℝ] ℝ)
    (hs : Function.Surjective J) (ht : ∃ v, v ≠ 0 ∧ J v = 0 ∧ target v = 0) :
    ∃! l : Y →ₗ[ℝ] ℝ, ∀ u, l (J u) = target u := by
  refine ⟨solve J target hs ht, solve_apply J target hs ht, ?_⟩
  intro l hl
  apply LinearMap.ext
  intro y
  obtain ⟨u,rfl⟩ := hs y
  exact (hl u).trans (solve_apply J target hs ht u).symm

/-- Pointwise solutions depend continuously on parameters as soon as the
Jacobian does. The right inverse used below is fixed at the base point. -/
theorem continuous {Z : Type} [TopologicalSpace Z]
    (J : Z → U →ₗ[ℝ] Y) (target : U →ₗ[ℝ] ℝ) (l : Z → Y →ₗ[ℝ] ℝ)
    (hc : ∀ u, Continuous fun z => J z u)
    (hs : ∀ z, Function.Surjective (J z)) (hl : ∀ z u, l z (J z u) = target u)
    (y : Y) : Continuous fun z => l z y := by
  rw [continuous_iff_continuousAt]
  intro a
  let C : Z → U →L[ℝ] Y := fun z => LinearMap.toContinuousLinearMap (J z)
  have hr : (C a).HasRightInverse :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional (hs a)
  obtain ⟨r,hr⟩ := hr
  let M : Z → Y →L[ℝ] Y := fun z => (C z).comp r
  have hm : Continuous M := continuous_clm_apply.mpr (fun w => hc (r w))
  have h1 : M a = 1 := ContinuousLinearMap.ext hr
  have hunit : ∀ᶠ z in 𝓝 a, IsUnit (M z) := by
    exact hm.continuousAt.preimage_mem_nhds
      (Units.isOpen.mem_nhds (show IsUnit (M a) by rw [h1]; exact isUnit_one))
  have hi : ContinuousAt Ring.inverse (M a) := by
    rw [h1]
    exact NormedRing.inverse_continuousAt (1 : (Y →L[ℝ] Y)ˣ)
  have hc' : ContinuousAt (fun z => Ring.inverse (M z) y) a :=
    (hi.comp hm.continuousAt).clm_apply continuousAt_const
  have hformula : ContinuousAt (fun z => target (r (Ring.inverse (M z) y))) a :=
    target.continuous_of_finiteDimensional.continuousAt.comp (r.continuous.continuousAt.comp hc')
  apply hformula.congr_of_eventuallyEq
  filter_upwards [hunit] with z hz
  have he : J z (r (Ring.inverse (M z) y)) = y :=
    congrArg (fun T : Y →L[ℝ] Y => T y) (Ring.mul_inverse_cancel (M z) hz)
  exact (congrArg (l z) he).symm.trans (hl z _)

end Row

/-- Continuity of the coordinates implies continuity of the rows when the
full-rank solves are available. This applies in particular to the circle of
directions parametrized in turns. -/
theorem System.regular_of_rank (D : System) (hc : D.Contacts)
    (hs : ∀ d e z, Function.Surjective ((D.B (D.A d e z)).comp uAxis))
    {Z : Type} [TopologicalSpace Z] (param : Z → Direction)
    (ha : ∀ d e, Continuous (fun z => D.A d e (param z))) :
    D.Regular param := by
  refine ⟨ha, ?_⟩
  intro d e y
  refine Row.continuous (fun z => (D.B (D.A d e (param z))).comp uAxis) (D.target d)
    (fun z => D.L d e (param z)) ?_ (fun z => hs d e (param z))
    (fun z => hc.row d e (param z)) y
  intro u
  exact (D.polarCLM.continuous.comp (ha d e)).clm_apply
    (show Continuous (fun _ : Z => uAxis u) from continuous_const)

/-- Contact data before choosing any rows. -/
structure ContactGeometry where
  B : V →ₗ[ℝ] V →ₗ[ℝ] Y
  contact : Fin 3 → Fin 4 → Direction → U
  target : Fin 3 → U →ₗ[ℝ] ℝ
  w : Fin 4 → ℝ

namespace ContactGeometry
variable (P : ContactGeometry)

def point (d : Fin 3) (e : Fin 4) (z : Direction) : V :=
  (1,z.val,P.contact d e z)

def jac (d : Fin 3) (e : Fin 4) (z : Direction) : U →ₗ[ℝ] Y :=
  (P.B (P.point d e z)).comp uAxis

structure Conditions : Prop where
  sum_w : ∑ e, P.w e = 0
  vanish : ∀ d e z, P.B (P.point d e z) (P.point d e z) = 0
  value : ∀ d e z, P.target d (P.contact d e z) = P.target d (P.contact d 0 z)
  coord : ∀ d e, Continuous (P.contact d e)
  rank : ∀ d e z, Function.Surjective (P.jac d e z)
  tangent : ∀ d e z, ∃ v, v ≠ 0 ∧ P.jac d e z v = 0 ∧ P.target d v = 0

def complete (h : P.Conditions) : System where
  B := P.B
  contact := P.contact
  target := P.target
  w := P.w
  L d e z := Row.solve (P.jac d e z) (P.target d) (h.rank d e z) (h.tangent d e z)

theorem contacts (h : P.Conditions) : (P.complete h).Contacts where
  sum_w := h.sum_w
  vanish d e z := ((P.complete h).G_zero_iff _).mpr (h.vanish d e z)
  value := h.value
  row d e z := Row.solve_apply (P.jac d e z) (P.target d) (h.rank d e z) (h.tangent d e z)

theorem regular (h : P.Conditions) {Z : Type} [TopologicalSpace Z]
    (param : Z → Direction) (hp : Continuous param) : (P.complete h).Regular param := by
  refine (P.complete h).regular_of_rank (P.contacts h) h.rank param ?_
  intro d e
  exact (show Continuous (fun _ : Z => (1 : ℝ)) from continuous_const).prodMk
    ((continuous_subtypeVal.comp hp).prodMk ((h.coord d e).comp hp))

theorem regular_angles (h : P.Conditions) : (P.complete h).Regular System.angles :=
  P.regular h _ System.angles_continuous

end ContactGeometry
#print axioms Row.unique
#print axioms Row.continuous
#print axioms ContactGeometry.contacts
#print axioms ContactGeometry.regular_angles
end Closing.Angular

