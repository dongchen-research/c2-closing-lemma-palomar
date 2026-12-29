module

public import ClosingVerification.LinkAdvance
public import ClosingVerification.Stage

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A tree built from the actual internal solutions of the matching
equations. Its joining relation is a single passage with the adjacent
link endpoints prescribed. -/
noncomputable section
namespace Closing.LinkRound

open Tuning Unfold Filter Topology
open scoped NNReal

variable {S U A B : Type}
  [NormedAddCommGroup S] [NormedAddCommGroup U] [NormedSpace ℝ S] [NormedSpace ℝ U]
  [MetricSpace A] [MetricSpace B]

namespace Data
variable {d : Data S U A B} {z : Triple S U} {r δ : ℝ}

/-- Comparison inputs allowing nonzero fast variables at both outer ends. -/
structure Enclosure (d : Data S U A B) (r δ : ℝ) (z : Triple S U) : Prop where
  estimate : ∃ (D : Scalar) (P : Passages) (ϱ η ε : ℝ),
    Round r ϱ D P ∧ z.1 ∈ intervals r ∧
    (∀ j, ∀ y ∈ intervals r, d.scalar j y = y + D y) ∧
    0 ≤ η ∧ 0 ≤ ε ∧
    let X := inputs r D P z.1
    let w := nominal S U X
    let a := endData r δ z
    (∀ j, dist (d.F j (arg a w j)) (d.scalar j (X j)) ≤ η) ∧
    (∀ i, dist (passage r P i (d.input a w i).1)
      (passage r P i (d.scalar i.castSucc (X i.castSucc))) ≤
      5/4 * dist (d.input a w i).1 (d.scalar i.castSucc (X i.castSucc))) ∧
    (∀ i, dist (d.H a w i) (passage r P i (d.input a w i).1,0,0) ≤ ε) ∧
    Metric.closedBall w (32*(ε+5/4*η)) ⊆ d.domain a

theorem Enclosure.solve [CompleteSpace S] [CompleteSpace U]
    (h : d.Enclosure r δ z) (hb : d.Bounds) :
    d.Solves (endData r δ z) (d.solution (endData r δ z)) := by
  obtain ⟨D,P,ϱ,η,ε,hr,hz,ho,hη,hε,ha,hs,hc,hm⟩ := h.estimate
  have h0 : inputs r D P z.1 0 = (endData r δ z).1 := by
    simp [inputs,chart,run,center,DigitsReal.digit,DigitsReal.width,endData]
  have hv : d.Comparison (endData r δ z) (inputs r D P z.1) (passage r P) η ε :=
    ⟨h0,nominal_step hr hz ho,ha,hs,hc⟩
  obtain ⟨w,hw,hf,_⟩ := compose hv hη hε hb hm hr.small.rpos
  have hsol : d.Solves (endData r δ z) w := ⟨hw,hf⟩
  rw [hb.solution_eq hsol]
  exact hsol

/-- One cell joining two old-link triples. -/
def joined (d : Data S U A B) (i : Fin 3) (p q : Triple S U) : Prop :=
  p ∈ d.link i.castSucc ∧ q ∈ d.link i.succ ∧
  (d.F i.castSucc p,d.R i.castSucc p,d.L i.succ q) ∈ d.cell i ∧
  d.C i (d.F i.castSucc p,d.R i.castSucc p,d.L i.succ q) = (q.1,q.2.1,p.2.2)

omit [MetricSpace A] [MetricSpace B] [NormedSpace ℝ S] [NormedSpace ℝ U] [NormedAddCommGroup S] [NormedAddCommGroup U] in
theorem Solves.joined {w : Inside S U} (h : d.Solves z w) (i : Fin 3) :
    d.joined i (arg z w i.castSucc) (arg z w i.succ) := by
  refine ⟨h.1.1 _,h.1.1 _,h.1.2 i,?_⟩
  have he := congrFun h.2 i
  change d.H z w i = _
  rw [he]
  fin_cases i <;> rfl

end Data

abbrev Boxes (S U : Type) := Digit → Set (Triple S U)
abbrev Domain (b : Boxes S U) (j : Digit) := ↥(b j)

structure Levels (b : Boxes S U) (A B : Type) [MetricSpace A] [MetricSpace B] where
  row : ℕ → Digit → Data S U A B
  r : ℝ
  δ : ℕ → ℝ
  rate : r ≤ 1/12
  ends : ∀ n, 0 ≤ δ n ∧ δ n ≤ r
  bounds : ∀ n e, (row n e).Bounds
  box : ∀ n e j, (row n e).link j ⊆ b j
  enclosure : ∀ n e, ∀ z ∈ b e, (row n e).Enclosure r (δ n) z

namespace Levels
variable {b : Boxes S U} [CompleteSpace S] [CompleteSpace U] (l : Levels b A B)
variable {Z : Type} (mark : ∀ e, Domain b e → Z)

def outer (n : ℕ) (e : Digit) (z : Domain b e) := endData l.r (l.δ n) z.val

def inner (n : ℕ) (e : Digit) (z : Domain b e) := (l.row n e).solution (l.outer n e z)

theorem solves (n : ℕ) (e : Digit) (z : Domain b e) :
    (l.row n e).Solves (l.outer n e z) (l.inner n e z) :=
  (l.enclosure n e z z.property).solve (l.bounds n e)

def child (n : ℕ) (e : Digit) (z : Domain b e) (j : Digit) : Domain b j :=
  ⟨arg (l.outer n e z) (l.inner n e z) j, l.box n e j ((l.solves n e z).1.1 j)⟩

def tree : Tree (Domain b) Z := ⟨mark,l.child⟩

theorem contracts (n : ℕ) : LipschitzWith (1/2 : ℝ≥0) ((l.tree mark).branchMap n) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  have hx := l.solves n 1 x
  have hy := l.solves n 1 y
  have hh := (l.bounds n 1).sublink_half (l.ends n).1 (l.ends n).2 l.rate
    (z := x.val) (t := y.val) hx.1 hy.1 hx.2 hy.2 1
  simpa only [NNReal.coe_div,NNReal.coe_ofNat,NNReal.coe_one] using! hh

def relation (n : ℕ) (a c : Z) :=
  ∃ (e : Digit) (i : Fin 3) (p : Domain b i.castSucc) (q : Domain b i.succ),
    (l.row n e).joined i p q ∧
    a = (l.tree mark).last n i.castSucc p ∧ c = (l.tree mark).first n i.succ q

theorem joins : (l.tree mark).Joins (l.relation mark) := by
  intro n e z i j h
  have h' : i.val < 3 := by omega
  let k : Fin 3 := ⟨i.val,h'⟩
  have hi : i = k.castSucc := rfl
  have hj : j = k.succ := Fin.ext h
  rw [hi,hj]
  exact ⟨e,k,l.child n e z k.castSucc, l.child n e z k.succ,
    (l.solves n e z).joined k,rfl,rfl⟩

/-- To obtain the diagram it remains to check paths for one cell between
two old links with compatible past and future. -/
theorem diagram (s : Local.Stage) (O : Set Global.M) (read : Z → Global.M)
    (compact : IsCompact (b 1)) (hne : (b 1).Nonempty)
    (hmark : Continuous (read ∘ mark 1)) (hO : ∀ w, read (mark 1 w) ∈ O)
    (path : ∀ n e (i : Fin 3) (p : Domain b i.castSucc) (q : Domain b i.succ),
      (l.row n e).joined i p q →
      let a := (l.tree mark).last n i.castSucc p
      let c := (l.tree mark).first n i.succ q
      Past (l.relation mark) a → Future (l.relation mark) c → s.path n (read a) (read c)) :
    s.Diagram O := by
  refine ⟨Domain b,inferInstance,isCompact_iff_compactSpace.mp compact,hne.to_subtype,
    Z,l.tree mark,l.relation mark,read,l.joins mark,?_,l.contracts mark,hmark,hO⟩
  rintro n a c ⟨e,i,p,q,hj,rfl,rfl⟩
  exact path n e i p q hj

#print axioms joins
#print axioms contracts
#print axioms diagram

end Levels
end Closing.LinkRound

