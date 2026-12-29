module

public import ClosingVerification.GlobalModel
public import ClosingVerification.Short.FiniteRecurrence
public import Mathlib.Dynamics.Ergodic.Ergodic

@[expose] public section
/-! Pointwise failure of the C² ergodic closing conclusion. -/
noncomputable section
namespace Closing.Mane
open Filter Topology Function MeasureTheory Set Global

scoped instance : MeasurableSpace M := borel M
scoped instance : BorelSpace M := ⟨rfl⟩

/-- Limits of periodic points for maps tending to f in the full C² topology. -/
def Approximable (f : Diff) (x : M) : Prop :=
  ∃ (g : ℕ → Diff) (p : ℕ → M),
    Tendsto g atTop (𝓝 f) ∧ Tendsto p atTop (𝓝 x) ∧
    ∀ i, ∃ n : ℕ, 0 < n ∧ IsPeriodicPt (g i : M → M) n (p i)

theorem approaches_iterate {f : Diff} {x : M} (h : Approximable f x) (j : ℕ) :
    Approximable f (f^[j] x) := by
  obtain ⟨g,p,hg,hp,ht⟩ := h
  refine ⟨g,fun i => (g i)^[j] (p i),hg,?_,?_⟩
  · induction j with
    | zero => exact hp
    | succ j ih =>
      simp only [iterate_succ_apply']
      exact (Global.eval_cont.tendsto (f,f^[j] x)).comp (hg.prodMk_nhds ih)
  · intro i
    obtain ⟨n,hn,hnp⟩ := ht i
    refine ⟨n,hn,?_⟩
    change (g i)^[n] ((g i)^[j] (p i)) = (g i)^[j] (p i)
    rw [← iterate_add_apply, Nat.add_comm n j, iterate_add_apply, hnp.eq]

theorem ae_not_approximable {f : Diff} {O : Set M} {ν : ProbabilityMeasure M}
    (hv : Ergodic (f : M → M) (ν : Measure M)) (ho : IsOpen O)
    (hm : 0 < (ν : Measure M) O) (hex : ∀ᶠ g : Diff in 𝓝 f, Excludes O g) :
    ∀ᵐ x ∂(ν : Measure M), ¬ Approximable f x := by
  let A : Set M := ⋃ j : ℕ, (f^[j]) ⁻¹' O
  have ha : IsOpen A := isOpen_iUnion fun j => ho.preimage (f.homeo.continuous.iterate j)
  have hsub : f ⁻¹' A ⊆ A := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (show f x ∈ A from hx)
    exact mem_iUnion.mpr ⟨j+1,by simpa only [mem_preimage, iterate_succ_apply] using hj⟩
  have hall : A =ᵐ[(ν : Measure M)] (univ : Set M) := by
    refine (hv.ae_empty_or_univ_of_preimage_ae_le ha.measurableSet.nullMeasurableSet
      (Eventually.of_forall fun _ hx => hsub hx)).resolve_left ?_
    intro hn
    have hinc : O ⊆ A := fun _ hx => mem_iUnion.mpr ⟨0,hx⟩
    exact hm.not_ge ((measure_mono hinc).trans (by rw [measure_congr hn,measure_empty]))
  filter_upwards [hall] with x hx hyp
  obtain ⟨j,hj⟩ := mem_iUnion.mp (show x ∈ A from hx.mpr (mem_univ _))
  obtain ⟨g,p,hg,hp,ht⟩ := approaches_iterate hyp j
  obtain ⟨i,he,hi⟩ := ((hg.eventually hex).and (hp.eventually (ho.mem_nhds hj))).exists
  obtain ⟨n,hn,hper⟩ := ht i
  exact he _ hi n hn hper

#print axioms ae_not_approximable
end Closing.Mane

