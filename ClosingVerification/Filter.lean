module

public import ClosingVerification.FilterPositive
public import ClosingVerification.CarryTrace

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The filtration step of Proposition 3.1. All quantitative hypotheses
are on a single arrow. The resulting nonempty list retains the original
marked positions, including repeated traversals of a shorter period. -/
namespace Closing.Filtration
open Concrete Homogeneous Carry Function Filter Topology

variable {X : Type} {r : Regions X} {g : X → X} {x : X} {vs : List Visit}
    {N : ℕ} {G : V → Out} {K : Set V} {δ : ℝ} {c : Readings X}

structure OrbitList (g : X → X) (r : Regions X) (x : X) (vs : List Visit) : Prop where
  nonempty : 0 < vs.length
  closed : g^[elapsed vs] x = x
  along : Along g (FullPiece g r) x vs
  positive : ∀ a ∈ vs, Positive a

theorem OrbitList.occurrence (h : OrbitList g r x vs) {a : Visit} {l u : List Visit}
    (he : vs = l ++ a :: u) :
    FullPiece g r (g^[elapsed l] x) a ∧ Positive a := by
  subst vs
  exact ⟨h.along.at_prefix,h.positive a (by simp)⟩

/-- The mark that closes a passage is the mark that starts the next
one. This identity makes the last link of the scalar strip cyclic. -/
theorem OrbitList.circuit (h : OrbitList g r x vs) (P : X → CarryTrace.Pair)
    (hlocal : ∀ y a, FullPiece g r y a → Positive a →
      ∃ z, CarryTrace.Passage 1 a (P y) z ∧ CarryTrace.Link z (P (g^[duration a] y))) :
    CarryTrace.Circuit 1 vs := by
  have strip (w : List Visit) (y : X) (ha : Along g (FullPiece g r) y w)
      (hp : ∀ a ∈ w, Positive a) :
      CarryTrace.Strip 1 (P y) w (P (g^[elapsed w] y)) := by
    induction w generalizing y with
    | nil => exact .nil _
    | cons a w ih =>
        obtain ⟨z,hp',hl⟩ := hlocal y a ha.1 (hp a (by simp))
        rw [elapsed,Nat.add_comm,iterate_add_apply]
        exact .cons hp' hl (ih _ ha.2 (fun b hb => hp b (List.mem_cons_of_mem _ hb)))
  have hs := strip vs x h.along h.positive
  rw [h.closed] at hs
  exact ⟨_,hs⟩

variable [TopologicalSpace X]

theorem filter_period (hs : r.Strict g) (ho : r.O ⊆ r.safe)
    (hq : ∀ y ∈ r.O, r.side y = true) (ht : Tolerance G K δ)
    (hb : ArrowBounds g r c G K δ) (hx : x ∈ r.O) (hn : 0 < N)
    (hper : IsPeriodicPt g N x) :
    ∃ vs, elapsed vs = N ∧ OrbitList g r x vs := by
  obtain ⟨hm,hl⟩ := r.filter_period hs ho hq hx hn hper
  obtain ⟨vs,he,ha⟩ := decompose hm (N := N) (by rw [hper.eq]; exact hm)
  have hv : vs ≠ [] := by
    rintro rfl
    change 0 = N at he
    omega
  have ha' : Along g (FullPiece g r) x vs := ha.restrict_orbit _ hl
  have hc : g^[elapsed vs] x = x := by rw [he,hper.eq]
  exact ⟨vs,he,List.length_pos_of_ne_nil hv,hc,ha',positive_cycle ht hb ha' hv hc⟩

/-- The uniform neighborhood is chosen before the period, independently
of the size of the visit list. -/
theorem persist_filter [CompactSpace X] {P : Type} [TopologicalSpace P]
    (maps : P → X → X) (hc : Continuous (fun z : P × X => maps z.1 z.2)) {p : P}
    (hs : r.Strict (maps p)) (ho : r.O ⊆ r.safe) (hq : ∀ y ∈ r.O, r.side y = true)
    (ht : Tolerance G K δ)
    (hb : ∀ᶠ q in 𝓝 p, ∃ c, ArrowBounds (maps q) r c G K δ) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ r.O, ∀ N, 0 < N → IsPeriodicPt (maps q) N x →
      ∃ vs, elapsed vs = N ∧ OrbitList (maps q) r x vs := by
  filter_upwards [r.persist maps hc hs,hb] with q hq' hb'
  obtain ⟨c,hc'⟩ := hb'
  exact fun _ hx _ hn hp => filter_period hq' ho hq ht hc' hx hn hp

#print axioms OrbitList.circuit
#print axioms filter_period
#print axioms persist_filter
end Closing.Filtration

