module

public import ClosingVerification.BaseBuilt
public import ClosingVerification.FiberNominal

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The same base map supplies the table and the uniform clock bound
used in the compactification of the fiber. -/
noncomputable section
open scoped ContDiff Manifold
open Filter Topology Set
namespace Closing.Fold
open Local
variable {r : Rates} {s : Formulas} {H : Base ≃ₘ[ℝ] Base} {C : Fin 4 → Collar}

theorem Built.near (a : Built s.rates H C) (i : Fin 4) (p : Base) (hp : H p ∈ (C i).K) :
    H =ᶠ[𝓝 p] physical s i := by
  rw [a.dom i] at hp
  obtain ⟨x,hx,e⟩ := hp
  obtain rfl := H.injective e
  exact (a.equations i x hx).trans (Eventually.of_forall fun q => (coords s i q).symm)

theorem Built.inverse (a : Built s.rates H C) : Escape.InverseRows box s H C :=
  fun i p hp _ => (a.near (s := s) i p hp).self_of_nhds

theorem clock :
    ∃ M : ℝ, ∀ r : Rates, Small r → ∀ H C, Built r H C → ∀ i, Escape.ClockBound (C i) M := by
  let K : Collar := ⟨univ,box.D,isOpen_univ,box.Dcomp,subset_univ _⟩
  obtain ⟨M,hM⟩ := Escape.clock_bound K
  refine ⟨M,?_⟩
  intro r hr H C a i p hp
  rw [a.dom i] at hp
  obtain ⟨x,hx,rfl⟩ := hp
  exact hM _ (interior_subset (a.traps.box x (strip_sub _ (core_strip hr i hx))))

#print axioms base_exists
#print axioms Built.inverse
#print axioms clock
end Closing.Fold
