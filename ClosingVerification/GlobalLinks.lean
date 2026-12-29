module

public import ClosingVerification.GlobalMarks
public import ClosingVerification.GlobalPassage

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! From finite-dimensional passage matches to recurrence for the
compactified map. No iterates of the global map occur in the input. -/
noncomputable section
namespace Closing.Fold
open Local Angular LinkRound Set Unfold
open Filter Topology
variable {Δ b s σ l R δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}

def value (B : Boxes Left Right) (i : Digit) (x : Domain B i) : Ends := x.val

namespace Family
variable (a : Family d b R s σ l δ K) (p : Rect s)

def visit (t : ℝ) := readMark a.r (s^4) t

structure Matches where
  B : Boxes Left Right
  compact : IsCompact (B 1)
  some : (B 1).Nonempty
  unit : B 1 ⊆ unitEnds
  level : Levels B Right Left
  t : ℝ
  pos : 0 ≤ t
  small : t ≤ s^4
  glue : ∀ n e (i : Fin 3) (x : Domain B i.castSucc) (y : Domain B i.succ),
    (level.row n e).joined i x y →
    let u := (level.tree (value B)).last n i.castSucc x
    let v := (level.tree (value B)).first n i.succ y
    Past (level.relation (value B)) u → Future (level.relation (value B)) v →
    a.Passage p n (a.visit t u) (a.visit t v)

theorem diagram (m : a.Matches p) : (a.member p).stage.Diagram (a.member p).regions.O := by
  refine m.level.diagram (value m.B) _ _ (chart true ∘ a.visit m.t) m.compact m.some ?_ ?_ ?_
  · exact ((Escape.chart_cont true).comp (readMark_cont a.r (s^4) m.t)).comp continuous_subtypeVal
  · intro w
    apply a.common p p
    apply a.marker_in p
    exact ⟨_,a.read_marker m.pos m.small (m.unit w.property),rfl⟩
  · intro n e i x y hj u v hp hf
    exact a.passage_path p (m.glue n e i x y hj hp hf)

theorem recurrence (m : a.Matches p) :
    ∃ x ∈ (a.member p).regions.O,
      Tendsto (fun k : ℕ => (a.member p).stage.map^[((14*4^k-2)/3)] x) atTop (𝓝 x) :=
  (a.member p).stage.returns (a.diagram p m)
#print axioms diagram
#print axioms recurrence
end Family
end Closing.Fold
