module

public import ClosingVerification.FilterVisits
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Compactness.Compact

@[expose] public section
/-! The two directions of escape in Section 3. The parameter space may
couple all coordinates. Compactness is used only for uniform persistence
of the strict conditions on pairs of endpoints. -/
open Function Filter Set Topology
namespace Closing.Filtration

variable {X : Type} {g : X → X} {x : X} {N : ℕ}

theorem propagate (P : X → Prop) (hp : P x)
    (h : ∀ n, P (g^[n] x) → P (g (g^[n] x))) : ∀ n, P (g^[n] x) := by
  intro n
  induction n with
  | zero => exact hp
  | succ n ih => rw [iterate_succ_apply']; exact h n ih

theorem propagate_back (hn : 0 < N) (hper : IsPeriodicPt g N x) (P : X → Prop)
    (hp : P x) (h : ∀ n, P (g (g^[n] x)) → P (g^[n] x)) : ∀ n, P (g^[n] x) := by
  have move (k n : ℕ) : P (g^[n+k] x) → P (g^[n] x) := by
    induction k generalizing n with
    | zero => exact id
    | succ k ih =>
        intro ht
        rw [show n + k.succ = n+1+k by omega] at ht
        have ht' := ih (n+1) ht
        rw [iterate_succ_apply'] at ht'
        exact h n ht'
  intro n
  have hle : n ≤ N*n := Nat.le_mul_of_pos_left n hn
  apply move (N*n-n) n
  rw [Nat.add_sub_of_le hle, (hper.mul_const n).eq]
  exact hp

/-- D is the base box, E the union of the three discarded strips.
F and B are the two escape sets in the fiber. All sets are viewed in
the full product space. The collars specify allowed pairs of endpoints. -/
structure Regions (X : Type) where
  D : Set X
  E : Set X
  F : Set X
  B : Set X
  firstCopy : Set X
  collar : Set (X × X)
  side : X → Bool
  O : Set X

namespace Regions
variable (r : Regions X)

def strips := r.D \ r.E
def bounded := r.strips \ (r.F ∪ r.B)
def safe := r.bounded ∩ r.firstCopy

/-- A legal arrow has both endpoints in the bounded first chart and
is inside the prescribed collar of one of the four transitions. -/
def Legal (g : X → X) (x : X) : Prop :=
  x ∈ r.safe ∧ g x ∈ r.safe ∧ (x,g x) ∈ r.collar

variable [TopologicalSpace X]

def conditions : Set (X × X) := {p |
    (p.2 ∈ closure r.D → p.1 ∈ interior r.D) ∧
    (p.2 ∈ closure r.E → p.1 ∈ interior r.E) ∧
    (p.1 ∈ closure r.strips → p.2 ∈ closure r.strips →
      (p.1 ∈ closure r.F → p.2 ∈ interior r.F) ∧
      (p.2 ∈ closure r.B → p.1 ∈ interior r.B)) ∧
    (p.1 ∈ closure r.safe → p.2 ∈ closure r.bounded →
      p.2 ∈ interior r.firstCopy ∧ p ∈ interior r.collar) ∧
    (p.1 ∈ closure r.O → p.2 ∈ interior {y | r.side y = false}) }

def Strict (g : X → X) := ∀ x, (x,g x) ∈ r.conditions

private theorem open_imp {Y : Type} [TopologicalSpace Y] {p q : Y → Prop}
    (hp : IsClosed {x | p x}) (hq : IsOpen {x | q x}) : IsOpen {x | p x → q x} := by
  have he : {x | p x → q x} = {x | p x}ᶜ ∪ {x | q x} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff,imp_iff_not_or]
  rw [he]
  exact hp.isOpen_compl.union hq

theorem conditions_open : IsOpen r.conditions := by
  have l (s : Set X) : IsClosed {p : X × X | p.1 ∈ closure s} :=
    isClosed_closure.preimage continuous_fst
  have m (s : Set X) : IsClosed {p : X × X | p.2 ∈ closure s} :=
    isClosed_closure.preimage continuous_snd
  have u (s : Set X) : IsOpen {p : X × X | p.1 ∈ interior s} :=
    isOpen_interior.preimage continuous_fst
  have v (s : Set X) : IsOpen {p : X × X | p.2 ∈ interior s} :=
    isOpen_interior.preimage continuous_snd
  exact (open_imp (m r.D) (u _)).inter <|
    (open_imp (m r.E) (u _)).inter <|
    (open_imp (l r.strips) (open_imp (m r.strips)
      ((open_imp (l r.F) (v _)).inter (open_imp (m r.B) (u _))))).inter <|
    (open_imp (l r.safe) (open_imp (m r.bounded)
      ((v r.firstCopy).inter isOpen_interior))).inter (open_imp (l r.O) (v _))

theorem persist [CompactSpace X] {P : Type} [TopologicalSpace P]
    (maps : P → X → X) (hc : Continuous (fun z : P × X => maps z.1 z.2)) {p : P}
    (h : r.Strict (maps p)) : ∀ᶠ q in 𝓝 p, r.Strict (maps q) := by
  have hop := r.conditions_open.preimage (continuous_snd.prodMk hc)
  obtain ⟨u,v,hu,_,hp,hv,huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := p)) (isCompact_univ (X := X)) hop (by
      rintro ⟨a,b⟩ ⟨ha,_⟩
      change a = p at ha
      subst a
      exact h b)
  filter_upwards [hu.mem_nhds (hp (mem_singleton p))] with q hq
  exact fun y => huv (show (q,y) ∈ u ×ˢ v from ⟨hq,hv (mem_univ _)⟩)

theorem filter_period (h : r.Strict g) (ho : r.O ⊆ r.safe)
    (hq : ∀ y ∈ r.O, r.side y = true)
    (hx : x ∈ r.O) (hn : 0 < N) (hper : IsPeriodicPt g N x) :
    Marked g r.side x ∧ ∀ n, r.Legal g (g^[n] x) := by
  have hs := ho hx
  have hd := propagate_back hn hper (· ∈ r.D) hs.1.1.1
    (fun n h' => interior_subset ((h _).1 (subset_closure h')))
  have he := propagate (g := g) (· ∉ r.E) hs.1.1.2
    (fun n h' he => h' (interior_subset ((h _).2.1 (subset_closure he))))
  have strip (n : ℕ) : g^[n] x ∈ r.strips := ⟨hd n,he n⟩
  have st (n : ℕ) : g (g^[n] x) ∈ r.strips := by
    rw [← iterate_succ_apply' g n x]; exact strip _
  have escape (n : ℕ) := (h (g^[n] x)).2.2.1
    (subset_closure (strip n)) (subset_closure (st n))
  have hf := propagate_back hn hper (· ∉ r.F) (fun hu => hs.1.2 (Or.inl hu))
    (fun n h' hf => h' (interior_subset ((escape n).1 (subset_closure hf))))
  have hb := propagate (g := g) (· ∉ r.B) (fun hu => hs.1.2 (Or.inr hu))
    (fun n h' hb => h' (interior_subset ((escape n).2 (subset_closure hb))))
  have bd (n : ℕ) : g^[n] x ∈ r.bounded :=
    ⟨strip n,fun h' => h'.elim (hf n) (hb n)⟩
  have b (n : ℕ) : g (g^[n] x) ∈ r.bounded := by
    rw [← iterate_succ_apply' g n x]; exact bd _
  have stay (n : ℕ) (hs : g^[n] x ∈ r.safe) :=
    (h _).2.2.2.1 (subset_closure hs) (subset_closure (b n))
  have ok := propagate (g := g) (· ∈ r.safe) hs
    (fun n hi => ⟨b n,interior_subset (stay n hi).1⟩)
  exact ⟨⟨hq _ hx,interior_subset ((h x).2.2.2.2 (subset_closure hx))⟩,
    fun n => ⟨ok n,⟨b n,interior_subset (stay n (ok n)).1⟩,
      interior_subset (stay n (ok n)).2⟩⟩

#print axioms persist
#print axioms filter_period
end Regions
end Closing.Filtration

