module

public import ClosingVerification.ExponentSupport
public import ClosingVerification.ExponentAllMarks
public import ClosingVerification.ExponentRuns
public import ClosingVerification.ExponentWeak

@[expose] public section
/-! Passing estimates for complete nominal blocks to actual return times
on the original compact manifold. -/
noncomputable section
open Set Topology Filter MeasureTheory
open scoped ENNReal
namespace Closing.Fold.Exponent
open Local Local.Escape Global Angular Nominal LinkRound Unfold Mane
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false
variable [des : Closing.Design] [fig : Closing.OvalData]
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {p : Rect s}
  (u : Rows.Plan m) (hp : u.InBox p) (hb : SwitchBound d R)

abbrev taggedSet (p : Rect s) : Set Tagged :=
  Marked (m.member p).stage.map.homeo (readAt u '' unitEnds)
    (decode m.r (s^4) u.t) (derivAt u p) (reverseAt u p) bound

abbrev runWindow (p : Rect s) (k : ℕ) : Set M :=
  Prod.fst '' WindowSet (m.member p).stage.map.homeo (m.member p).regions.O (taggedSet u p) k

theorem compact_runWindow (p : Rect s) (k : ℕ) : IsCompact (runWindow u p k) :=
  (compact_window (compact_marked (coord_data u p) bound) (m.member p).openSet
    (m.member p).stage.map.homeo k).image continuous_fst

theorem readAt_subset (p : Rect s) : readAt u '' unitEnds ⊆ (m.member p).regions.O := by
  rintro _ ⟨x,hx,rfl⟩
  exact (m.common p p) ((m.marker_in p) ⟨_,m.read_marker u.tpos.le u.tle hx,rfl⟩)

include hb in
theorem segment_window (n : ℕ) (j : Fin 4) (z : Domain (RoundBox.box (s^4)) j)
    {i k : ℕ} (hl : k ≤ i) (hr : i+k < span n + 1)
    (ho : (m.member p).stage.map^[i] (readAt u (point u hp n j z)) ∈ (m.member p).regions.O) :
    (m.member p).stage.map^[i] (readAt u (point u hp n j z)) ∈ runWindow u p k := by
  obtain ⟨X,w,hX,hw⟩ := run_data u hp hb n j z
  have ht := tag_run (coord_data u p) hX hw
  have hm : ∀ r < span n + 1,
      (m.member p).stage.map^[r] (readAt u (point u hp n j z)) ∈ (m.member p).regions.O →
       r ∈ marks 0 n := fun r hr => all_marks u hp hb n j z r (by omega)
  have hi := hm i (by omega) ho
  exact ⟨_,⟨(ht i hi).2,accurate_of_visits (g := (m.member p).stage.map.homeo)
    hm hl hr⟩,by rw [shift_iter]⟩

include hb in
/-- This includes partial prefixes of the complete blocks. Initial
points, depths, and upper digits may vary with the segment. -/
theorem weak_physical_ae
    {N k : ℕ → ℕ} (j : ℕ → Fin 4) (z : ∀ n, Domain (RoundBox.box (s^4)) (j n))
    (ht : Tendsto N atTop atTop) (hbnd : ∀ n, N n ≤ span (k n) + 1)
    {μ ν : ProbabilityMeasure M}
    (hμ : MapClusterPt μ atTop (fun n =>
      (empiricalMeasure ((m.member p).stage.map : M → M)
        (readAt u (point u hp (k n) (j n) (z n))) (N n - 1)).toProbabilityMeasure))
    (hν : Ergodic ((m.member p).stage.map : M → M) (ν : Measure M))
    (hs : (ν : Measure M).support ⊆ (μ : Measure M).support) :
    ∀ᵐ x ∂(ν : Measure M), x ∈ (m.member p).regions.O →
      Physical (m.member p).stage.map.homeo (m.member p).regions.O (readAt u '' unitEnds)
        (decode m.r (s^4) u.t) (derivAt u p) (reverseAt u p) bound x := by
  apply physical_ae (coord_data u p) (m.member p).openSet _ hν hs
  intro y hy ho a
  apply closure_mono _ (FiniteVisits.support_aux ht hμ hy (m.member p).openSet ho a)
  rintro _ ⟨n,i,hi,hj,rfl,hh⟩
  exact segment_window u hp hb (k n) (j n) (z n) hi (hj.trans_le (hbnd n)) hh


include hp hb in
theorem window_runs :
    FiniteVisits.WindowSegments ((m.member p).stage.map : M → M)
      (readAt u '' unitEnds) (3/14) (fun k x => x ∈ runWindow u p k) := by
  intro n
  let z : Domain (RoundBox.box (s^4)) 1 := ⟨_,RoundBox.box_base (pow_pos m.scale.pos 4) _⟩
  obtain ⟨X,w,h,_⟩ := run_data u hp hb (n+1) 1 z
  refine ⟨span (n+1)+1,readAt u (point u hp (n+1) 1 z),marks 0 (n+1),
    by rw [span,gap]; omega,?_,?_⟩
  · intro i hi
    obtain ⟨hl,hK,he,_⟩ := h i hi
    have hx : (m.member p).stage.map^[i] (readAt u (point u hp (n+1) 1 z)) ∈
        readAt u '' unitEnds := ⟨_,hK,he.symm⟩
    refine ⟨hl,hx,?_⟩
    intro k hk
    exact segment_window u hp hb (n+1) 1 z (by omega) (by omega) (readAt_subset u p hx)
  · have ha : 3*(span (n+1)+1) ≤ 14 * 4^(n+1) := by
      have hh := returnTime_eq (n+1)
      unfold returnTime gap at hh
      omega
    rw [card_marks]
    have he : (3:ℝ)*↑(span (n+1)+1) ≤ 14*↑(4^(n+1):ℕ) := by exact_mod_cast ha
    linarith

include hp hb in
/-- A compact set of positive mass with the actual return times for the
selected ergodic probability. -/
theorem physical_exists :
    ∃ ν : ProbabilityMeasure M, Ergodic ((m.member p).stage.map : M → M) (ν : Measure M) ∧
      ∃ A : Set M, IsCompact A ∧ A ⊆ (m.member p).regions.O ∧
        ENNReal.ofReal (3/14) ≤ (ν : Measure M) A ∧
        ∀ x ∈ A, actual (m.member p).stage.map.homeo (m.member p).regions.O x ∈ taggedSet u p := by
  have H := coord_data u p
  obtain ⟨ν,hν,hm⟩ := FiniteVisits.ergodic_windows (m.member p).stage.map.homeo.continuous
    (H.compact.image H.cont) (fun n => (compact_runWindow u p n).isClosed)
    (window_runs u hp hb)
  refine ⟨ν,hν,(readAt u '' unitEnds) ∩ {x | ∀ n, x ∈ runWindow u p n},?_,
    fun _ hx => readAt_subset u p hx.1,hm,?_⟩
  · apply (H.compact.image H.cont).inter_right
    rw [ofPred_forall]
    exact isClosed_iInter fun n => (compact_runWindow u p n).isClosed
  · intro x hx
    exact actual_marked H (m.member p).openSet (readAt_subset u p hx.1)
      (fun n => subset_closure (hx.2 n))

#print axioms weak_physical_ae
#print axioms physical_exists
end Closing.Fold.Exponent


