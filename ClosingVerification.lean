module

public import ClosingVerification.C2Closing
public import ClosingVerification.ExponentFinal
public import Construction
public import ClosingVerification.ManeErgodic
public import ClosingVerification.ManePoint
public import ClosingVerification.Short.ShortMain

@[expose] public section
/-!
Theorem 1.1. The independent real tuple is chosen within the proof.
The dependence of the switch on the parameter tuple has been eliminated.
-/
namespace Closing.Analytic
open Filter Topology Global Function

theorem theorem_1_1 : Global.Statement := by
  obtain ⟨Δ,des,fig,hΔ,he,hs,⟨d⟩⟩ := construction
  exact @from_switch des fig Δ hΔ he hs d

/-- A version with an explicit open neighborhood in the full space of
C² diffeomorphisms. Both the recurrent point and the excluded open set
are fixed before the perturbation is universally quantified. -/
theorem theorem_1_1_explicit :
    ∃ (f : Diff) (x : M) (O : Set M) (V : Set Diff),
    Smooth f ∧ Recurrent f x ∧ IsOpen O ∧ x ∈ O ∧
      IsOpen V ∧ f ∈ V ∧
      ∀ g ∈ V, ∀ y ∈ O, ∀ n : ℕ, 0 < n → ¬ IsPeriodicPt (g : M → M) n y := by
  obtain ⟨f,hf,x,hx,O,ho,hm,he⟩ := theorem_1_1
  obtain ⟨V,hv,hopen,hmem⟩ := mem_nhds_iff.mp he
  exact ⟨f,x,O,V,hf,hx,ho,hm,hopen,hmem,fun g hg => hv hg⟩

open MeasureTheory
open scoped Closing.Mane

/-- The measure and nonapproximation part of Corollary 1.2. The same smooth map, recurrent point and open set as
in Theorem 1.1 admit an ergodic probability of mass at least 3/14 on O.
Even approximation by periodic points of C² perturbations fails a.e. -/
theorem corollary_1_2 :
    ∃ (f : Diff) (x : M) (O : Set M) (V : Set Diff) (ν : ProbabilityMeasure M),
    Smooth f ∧ Recurrent f x ∧ IsOpen O ∧ x ∈ O ∧
      IsOpen V ∧ f ∈ V ∧ (∀ g ∈ V, Excludes O g) ∧
      Ergodic (f : M → M) (ν : Measure M) ∧
      ENNReal.ofReal (3/14) ≤ (ν : Measure M) O ∧
      ∀ᵐ y ∂(ν : Measure M), ¬ Mane.Approximable f y := by
  obtain ⟨Δ,des,fig,hΔ,he,hs,⟨d⟩⟩ := construction
  obtain ⟨f,x,O,K,hf,hx,ho,hxo,hex,hK,hin,hseg⟩ :=
    @marked_from_switch des fig Δ hΔ he hs d
  obtain ⟨μ,hi,hm⟩ := FiniteVisits.invariant f.homeo.continuous hK hseg
  obtain ⟨ν,hν,hge⟩ := Mane.ergodic_max f.homeo.continuous hK μ hi
  have hmass := hm.trans (hge.trans (measure_mono hin))
  have hpos := (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3/14)).trans_le hmass
  obtain ⟨V,hv,hopen,hmem⟩ := mem_nhds_iff.mp hex
  exact ⟨f,x,O,V,ν,hf,hx,ho,hxo,hopen,hmem,fun g hg => hv hg,hν,hmass,
    Mane.ae_not_approximable hν ho hpos hex⟩

#print axioms corollary_1_2
#print axioms C2.Transfer.section_ten
#print axioms construction
#print axioms theorem_1_1
#print axioms theorem_1_1_explicit
end Closing.Analytic
