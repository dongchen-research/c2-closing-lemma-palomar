module

public import ClosingVerification.C2Tests
public import ClosingVerification.C2Coordinates

@[expose] public section
/-! The compact-open C² topology defined by source and target charts.
Each test concerns only the forward map. -/
noncomputable section
open Filter Set Function Topology
open scoped ContDiff
namespace Closing.Charts
open Global Center
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

abbrev LocalJet := X × (X →L[ℝ] X) × (X →L[ℝ] X →L[ℝ] X)

def jet (v : X → X) (z : X) : LocalJet :=
  (v z,fderiv ℝ v z,fderiv ℝ (fderiv ℝ v) z)

def chartDomain {C : Set Chart} (i : C × C) (g : Diff) : Set X :=
  domain i.1.val i.2.val g

def chartJet {C : Set Chart} (i : C × C) (g : Diff) : X → LocalJet :=
  jet (coord i.1.val i.2.val g)

/-- Subbasic sets require K to stay in the coordinate domain and the
values and derivatives through order 2 on K to lie in W, for K compact
and W open in the space of triples. No inverse of g occurs in a test. -/
@[instance_reducible] def topologyOf (C : Set Chart) : TopologicalSpace Diff :=
  tests (chartDomain (C := C)) (chartJet (C := C))

variable {C : Set Chart} {P : Type} [TopologicalSpace P]

theorem chartJet_cont (i : C × C) (q : Diff) (x : X) (hx : x ∈ chartDomain i q) :
    ContinuousAt (chartJet i q) x := by
  have hc := coord_smooth (c := i.1.val) (d := i.2.val) q.forward hx (by decide)
  have hd := hc.fderiv_right (m := 1) (by decide)
  exact hc.continuousAt.prodMk_nhds
    (hd.continuousAt.prodMk_nhds (hd.fderiv_right (m := 0) (by decide)).continuousAt)

theorem continuous_topologyOf_iff (C : Set Chart) (g : P → Diff) :
    @Continuous P Diff _ (topologyOf C) g ↔ InCharts C (fun p => (g p : M → M)) := by
  unfold topologyOf
  rw [continuous_tests_iff (chartDomain (C := C)) chartJet g
    (fun i s => open_domain i.1.val i.2.val (g := (s : M → M)) s.homeo.continuous)
    chartJet_cont]
  constructor
  · intro H c hc d hd b hb
    obtain ⟨hn,hj⟩ := H (⟨c,hc⟩,⟨d,hd⟩) b hb
    refine ⟨hn,?_,hj.fst,hj.snd.fst,hj.snd.snd⟩
    exact hn.mono fun z hz => coord_smooth (g z.1).forward hz (by decide)
  · rintro H ⟨⟨c,hc⟩,⟨d,hd⟩⟩ b hb
    obtain ⟨hn,hj⟩ := H c hc d hd b hb
    exact ⟨hn,hj.value.prodMk_nhds (hj.first.prodMk_nhds hj.second)⟩

#print axioms continuous_topologyOf_iff
end Closing.Charts
