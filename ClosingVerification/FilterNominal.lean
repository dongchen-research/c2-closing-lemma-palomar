module

public import ClosingVerification.Filter
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The positive-dwell-time estimates persist by checking four
strict inequalities on the four closed sets of possible arrows of
the nominal map. The orbit period does not enter the choice. -/
noncomputable section
namespace Closing.Filtration
open Concrete Homogeneous Set Filter Topology
variable {X : Type} [TopologicalSpace X]

structure Charts (X : Type) [TopologicalSpace X] where
  y : C(X,ℝ)
  z : C(X,Z)
  u : C(X × X,U)
  l : C(X,ℝ)
  w : C(X,ℝ)
  t : C(X,ℝ)
  v : C(X,ℝ)

namespace Charts
variable (c : Charts X) (G : V → Out) (K : Set V) (δ : ℝ)
def values : Readings X := ⟨c.y,fun x => ‖c.z x‖,c.l,c.w,c.t,c.v⟩
def lift (p : X × X) : V := (c.y p.1,c.z p.2,c.u p)

def test : Bool → Bool → Set (X × X)
  | false,false => {p | c.l p.2 < δ/4 ∧ |c.y p.2| < |c.y p.1|/10 + 1/20}
  | true,true => {p | c.w p.1 < δ/4 ∧ |‖c.z p.1‖| < |‖c.z p.2‖|/10 + 1/20 ∧
      -(1/128) < c.v p.2}
  | true,false => {p | c.l p.2 < δ/4 ∧ c.w p.1 < δ/4 ∧ |c.y p.2-1| < δ ∧
      |‖c.z p.1‖-1| < δ ∧ c.t p.2 < 1/32 + 2 * max (-c.v p.1) 0}
  | false,true => {p | c.lift p ∈ interior K ∧
      ‖G (c.lift p)‖ < c.l p.1 + c.w p.2 + δ/2 ∧
      tin (c.lift p) < c.t p.1 + 1/64 ∧ vout (c.lift p) < c.v p.2 + 1/64}

theorem test_open (hc : Continuous G) (i j : Bool) : IsOpen (c.test G K δ i j) := by
  have h : Continuous c.lift := by unfold lift; fun_prop
  have ht : Continuous tin := by unfold tin; fun_prop
  have hv : Continuous vout := by unfold vout; fun_prop
  have hK : IsOpen {p | c.lift p ∈ interior K} := isOpen_interior.preimage h
  cases i <;> cases j <;> simp only [test,ofPred_and]
  all_goals repeat' first | apply IsOpen.inter | exact hK | apply isOpen_lt
  all_goals fun_prop

def domain (r : Regions X) (i j : Bool) := closure {p : X × X |
  p.1 ∈ r.safe ∧ p.2 ∈ r.safe ∧ p ∈ r.collar ∧ r.side p.1 = i ∧ r.side p.2 = j}

def Nominal (r : Regions X) (f : X → X) :=
  ∀ i j x, (x,f x) ∈ domain r i j → (x,f x) ∈ c.test G K δ i j

theorem bounds {r : Regions X} {g : X → X} (hn : c.Nominal G K δ r g) :
    ArrowBounds g r c.values G K δ := by
  have hh (i j : Bool) (x : X) (h : r.Legal g x) (hi : r.side x = i) (hj : r.side (g x) = j) :=
    hn i j x (subset_closure ⟨h.1,h.2.1,h.2.2,hi,hj⟩)
  constructor
  · intro x h hm
    have ha := hh _ _ x h hm.1 hm.2
    exact ⟨ha.2.2.1.le,ha.2.2.2.1.le,ha.2.2.2.2.le⟩
  · intro x h hy
    cases hx : r.side x <;> exact (hh _ _ _ h hx hy).1.le
  · intro x h hx
    cases hy : r.side (g x)
    · exact (hh _ _ _ h hx hy).2.1.le
    · exact (hh _ _ _ h hx hy).1.le
  · intro x h hx hy
    exact (hh _ _ _ h hx hy).2.le
  · intro x h hx hy
    have ha := hh _ _ _ h hx hy
    exact ⟨ha.2.1.le,ha.2.2.le⟩
  · intro x h hx hy
    have ha := hh _ _ _ h hx hy
    exact ⟨c.lift (x,g x),interior_subset ha.1,rfl,rfl,ha.2.1.le,ha.2.2.1.le,ha.2.2.2.le⟩

theorem persist [CompactSpace X] {P : Type} [TopologicalSpace P]
    (hg : Continuous G) (maps : P → X → X)
    (hc : Continuous (fun z : P × X => maps z.1 z.2))
    {r : Regions X} {p : P} (hn : c.Nominal G K δ r (maps p)) :
    ∀ᶠ q in 𝓝 p, ArrowBounds (maps q) r c.values G K δ := by
  suffices h : ∀ᶠ q in 𝓝 p, c.Nominal G K δ r (maps q) from h.mono fun _ => c.bounds G K δ
  unfold Nominal
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have ho : IsOpen ((domain r i j)ᶜ ∪ c.test G K δ i j) :=
    isClosed_closure.isOpen_compl.union (c.test_open G K δ hg i j)
  obtain ⟨a,b,ha,_,hp,hb,hab⟩ := generalized_tube_lemma
    (isCompact_singleton (x := p)) (isCompact_univ (X := X))
    (ho.preimage (continuous_snd.prodMk hc)) (by
      rintro ⟨p',x⟩ ⟨h,_⟩
      change p' = p at h
      subst p'
      exact or_iff_not_imp_left.mpr (fun h' => hn i j x (not_not.mp h')))
  filter_upwards [ha.mem_nhds (hp (mem_singleton p))] with q hq
  intro x hx
  exact (hab (show (q,x) ∈ a ×ˢ b from ⟨hq,hb (mem_univ _)⟩)).resolve_left (fun h => h hx)

#print axioms persist
end Charts
end Closing.Filtration

