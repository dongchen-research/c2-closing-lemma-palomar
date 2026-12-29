module

public import ClosingVerification.Local
public import ClosingVerification.Unfold

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Build the nominal map from a base and the four fiber collars.
Recurrence needs only local paths between successive marks that
have both a predecessor and a successor. -/
noncomputable section
open scoped NNReal
open Filter Topology Set
namespace Closing.Local
open Global Unfold

structure Stage where
  model : Formulas
  A : Fin 4 → Set Model
  data : model.Attachment A

namespace Stage
variable (s : Stage)

open scoped ContDiff
/-- Use one cutoff per pair of sets. This makes the time independent of
the fiber isotopy over a given collar. -/
def goodTime (U K : Set Base) (f : Base → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
    (∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = 1) ∧ IsCompact (closure (Function.support f)) ∧
    closure (Function.support f) ⊆ U

theorem hasTime (p : Patch) : ∃ f, goodTime p.U p.K f := by
  obtain ⟨c⟩ := cut_exists p
  exact ⟨c.f,c.smooth,c.bound,c.cover,c.comp,c.sub⟩

def makeCut (p : Patch) : Cut p :=
  let h := (hasTime p).choose_spec
  ⟨(hasTime p).choose,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

theorem time_eq {p q : Patch} (hu : p.U = q.U) (hk : p.K = q.K) :
    (makeCut p).f = (makeCut q).f := by
  have he (U K U' K' : Set Base) (h : ∃ f, goodTime U K f) (h' : ∃ f, goodTime U' K' f)
      (hu : U = U') (hk : K = K') : h.choose = h'.choose := by subst U'; subst K'; rfl
  exact he _ _ _ _ (hasTime p) (hasTime q) hu hk

def cuts (i : Fin 4) : Cut (s.data.p i) := makeCut (s.data.p i)

def fibers := patchField s.data.p s.cuts
def core := skew s.data.H s.fibers

theorem compact_map :
    ∃ g : Global.Diff, Smooth g ∧ (∀ x, g (intoM x) = intoM (s.core x)) ∧
      ∀ x : M, x.1 = pole → (g : M → M) =ᶠ[𝓝 x] id := by
  have hf := patched_smooth s.data.p s.cuts s.data.disjoint (fun φ => φ) (fun _ => rfl)
    (fun i => (s.data.p i).fw)
  have hi := patched_smooth s.data.p s.cuts s.data.disjoint (fun φ => φ.symm) (fun _ => rfl)
    (fun i => (s.data.p i).bw)
  exact compactify s.core (skew_smooth _ hf) (skew_back _ hi)
    (skew_supported s.data.compact ⟨_,carrier_compact s.data.p s.cuts,
      fun _ => patch_outside _ _ s.data.disjoint⟩)

def map : Global.Diff := s.compact_map.choose
theorem smooth : Smooth s.map := s.compact_map.choose_spec.1
theorem chart_eq (i : Fin 4) (x : Model) (hx : x ∈ s.A i) :
    s.map (chart (source i) x) = chart (target i) (s.model.step i x) := by
  have hb := s.data.base_eq i x hx
  rw [s.model.compatibility] at hb
  have hi := congrArg s.data.H.symm hb
  rw [s.data.H.symm_apply_apply] at hi
  have hk := s.data.inside i x hx
  have hf := patch_at s.data.p s.cuts s.data.disjoint i ((s.data.p i).inside hk)
  rw [((s.cuts i).cover _ hk).self_of_nhds] at hf
  refine (s.compact_map.choose_spec.2.1 (basePos (source i) x,fiberPos (source i) x)).trans ?_
  change intoM (s.data.H.symm (basePos (source i) x),
    patchField s.data.p s.cuts (basePos (source i) x) (fiberPos (source i) x)) = _
  rw [← hi,hf,s.data.fiber_eq i x hx]
  rfl

def arrow (x y : M) : Prop :=
  ∃ i p, p ∈ s.A i ∧ x = chart (source i) p ∧ y = chart (target i) (s.model.step i p)

def path (n : ℕ) (x y : M) : Prop :=
  ∃ a : ℕ → M, a 0 = x ∧ a (gap n) = y ∧ ∀ j < gap n, s.arrow (a j) (a (j+1))

theorem follow {n : ℕ} {x y : M} (h : s.path n x y) :
    (s.map : M → M)^[gap n] x = y := by
  obtain ⟨a,hx,hy,ha⟩ := h
  suffices hh : ∀ i ≤ gap n, (s.map : M → M)^[i] x = a i from (hh _ le_rfl).trans hy
  intro i hi
  induction i with
  | zero => exact hx.symm
  | succ i ih =>
    obtain ⟨k,p,hp,he,hq⟩ := ha i hi
    rw [Function.iterate_succ_apply',ih (by omega),he,hq]
    exact s.chart_eq k p hp

def Diagram (O : Set M) : Prop :=
  ∃ (D : Digit → Type) (_ : MetricSpace (D 1)), CompactSpace (D 1) ∧ Nonempty (D 1) ∧
  ∃ (Z : Type) (T : Tree D Z) (R : Step Z) (read : Z → M),
    T.Joins R ∧ (∀ n a b, R n a b → Past R a → Future R b → s.path n (read a) (read b)) ∧
    (∀ n, LipschitzWith (1/2 : ℝ≥0) (T.branchMap n)) ∧
    Continuous (read ∘ T.mark 1) ∧ (∀ w, read (T.mark 1 w) ∈ O)

theorem links {O : Set M} (h : s.Diagram O) : Links (s.map : M → M) O := by
  obtain ⟨D,m,c,v,Z,T,R,read,hj,ha,hr⟩ := h
  exact ⟨D,m,c,v,Z,T,R,read,hj,fun n a b h hp hf => s.follow (ha n a b h hp hf),hr⟩

theorem returns {O : Set M} (h : s.Diagram O) :
    ∃ x ∈ O, Tendsto (fun k : ℕ => s.map^[((14*4^k-2)/3)] x) atTop (𝓝 x) :=
  recurrence_time (s.links h)

#print axioms chart_eq
#print axioms returns
end Stage
end Closing.Local

