module

public import ClosingVerification.UnfoldRuns
public import ClosingVerification.UnfoldBranch

@[expose] public section
/-! Section 6, unfolding. The local hypotheses here concern the four
children at one level and the agreement of a single passage in a
bi-infinite solution with the global map. Neither an infinite solution
nor any return to the initial neighborhood is a hypothesis. -/
noncomputable section
open Filter Topology
open scoped NNReal

namespace Closing.Unfold

variable {X Z : Type} {D : Digit → Type}

theorem returnTime_top : Tendsto returnTime atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => n) ?_ tendsto_id
  intro n
  rw [returnTime,gap]
  omega

namespace Tree
variable (T : Tree D Z)

/-- One further type-one choice below either middle child brings the
two arguments into the same parameter space. -/
def comparison (w : ℕ → D 1) (n : ℕ) : D 1 :=
  T.child n 2 (T.child (n+1) 1 (w (n+2)) 2) 1

theorem focus_down (n : ℕ) (v : D 1) :
    T.focus n 1 v = T.mark 1 (down T.branchMap 0 n v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [focus,ih,down,Nat.zero_add]; rfl

variable [MetricSpace (D 1)] [CompactSpace (D 1)]
    {f : X → X} {read : Z → X} {R : Step Z}

/-- A quantitative statement for all returns to the all-ones mark.
Here the diameter is taken before applying the continuous mark solve. -/
theorem returns (h : T.Joins R) (ha : Agrees R f read)
    (hc : ∀ n, LipschitzWith (1/2 : ℝ≥0) (T.branchMap n))
    {w : ℕ → D 1} (hw : ∀ k, T.branchMap k (w (k+1)) = w k) (n : ℕ) :
    ∃ v : D 1,
      f^[returnTime (n+1)] (read (T.mark 1 (w 0))) = read (T.mark 1 v) ∧
      dist v (w 0) ≤ (1/2 : ℝ)^n * Metric.diam (Set.univ : Set (D 1)) := by
  refine ⟨down T.branchMap 0 n (T.comparison w n),?_,
    uniform_bound T.branchMap hc hw 0 n _⟩
  rw [T.orbit_hit h hw ha (n+1),focus,T.focus_down]
  rfl

theorem recurrent_mark [TopologicalSpace X] (h : T.Joins R) (ha : Agrees R f read)
    (hc : ∀ n, LipschitzWith (1/2 : ℝ≥0) (T.branchMap n))
    (hm : Continuous (read ∘ T.mark 1))
    {w : ℕ → D 1} (hw : ∀ k, T.branchMap k (w (k+1)) = w k) :
    Tendsto (fun n => f^[returnTime n] (read (T.mark 1 (w 0)))) atTop
      (𝓝 (read (T.mark 1 (w 0)))) := by
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have ht := down_limit T.branchMap hc hw 0 (T.comparison w)
  refine (hm.continuousAt.tendsto.comp ht).congr ?_
  intro n
  simp only [Function.comp_apply,T.orbit_hit h hw ha,focus,T.focus_down]
  rfl

end Tree

variable [TopologicalSpace X] {f : X → X} {O : Set X}

/-- Data to be supplied by the link construction. The metric on the
chosen compact domain can come from any of the normalizations. The
other three domains require no topology for this part of the proof.
The type Z allows auxiliary variables of the extended equations. -/
def Links (f : X → X) (O : Set X) : Prop :=
  ∃ (D : Digit → Type) (_ : MetricSpace (D 1)), CompactSpace (D 1) ∧ Nonempty (D 1) ∧
  ∃ (Z : Type) (T : Tree D Z) (R : Step Z) (read : Z → X),
    T.Joins R ∧ Agrees R f read ∧
    (∀ n, LipschitzWith (1/2 : ℝ≥0) (T.branchMap n)) ∧
    Continuous (read ∘ T.mark 1) ∧ (∀ w, read (T.mark 1 w) ∈ O)

/-- Simpler interface when each local joining equation is already
known for the actual map, even before taking the two-sided limit. -/
theorem links_of_joins [MetricSpace (D 1)] [CompactSpace (D 1)] [Nonempty (D 1)]
    (T : Tree D X) (h : T.Joins (fun n x y => f^[gap n] x = y))
    (hc : ∀ n, LipschitzWith (1/2 : ℝ≥0) (T.branchMap n))
    (hm : Continuous (T.mark 1)) (ho : ∀ w, T.mark 1 w ∈ O) : Links f O :=
  ⟨D, inferInstance, inferInstance, inferInstance, X, T, _, id, h,
    fun _ _ _ he _ _ => he, hc, hm, ho⟩

theorem recurrence_time (h : Links f O) :
    ∃ x ∈ O, Tendsto (fun k : ℕ => f^[((14*4^k-2)/3)] x) atTop (𝓝 x) := by
  obtain ⟨D,metric,compact,ne,Z,T,R,read,hj,ha,hc,hm,ho⟩ := h
  obtain ⟨w,hw,_⟩ := unique_branch T.branchMap hc
  refine ⟨read (T.mark 1 (w 0)),ho _,?_⟩
  simpa only [returnTime_formula] using T.recurrent_mark hj ha hc hm hw

theorem recurrence (h : Links f O) :
    ∃ x ∈ O, ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
      Tendsto (fun i => f^[n i] x) atTop (𝓝 x) := by
  obtain ⟨x,hx,ht⟩ := recurrence_time h
  exact ⟨x,hx,returnTime,returnTime_top,by simpa only [returnTime_formula] using ht⟩

#print axioms Tree.returns
#print axioms recurrence_time
#print axioms recurrence
end Closing.Unfold

