module

public import ClosingVerification.WindowUniform
public import ClosingVerification.CarryTrace
public import ClosingVerification.CarryBound

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Section 8 with k = i+1. All estimates concern the same list of visits
and the same forward sequence. The first bad index is not part of the
input, and the bounds are used only up to that index. -/
noncomputable section
namespace Closing.Window
open DigitsReal Rotation Phase Filter Topology Set
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
variable {M J : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {F : Variation M J} {b θ C : ℝ} {L : ℕ} {x y : Record M J} {f : Tape M J}

open Carry CarryImprovement

/-- The ratio of the two actual clock moduli is α. With s=r^(1/4)
the scaled radial parameter is (α^k - 1)/s^9. -/
def Advance (s β ω α : ℝ) (x y : Record M J) : Prop :=
  z y = z x + (ω : Direction) ∧
  (jet x).1 = β^2 • (jet y).1 ∧ (jet x).2.1 = -β • (jet y).2.1 ∧
  s^9 * (jet y).2.2 + 1 = α * (s^9 * (jet x).2.2 + 1) ∧
  U x = -β * U y ∧ W x = -β * W y

theorem prior_of_advance {s β ω α : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hα : |α - 1| ≤ s^120) (hc : 2 ≤ C)
    (hg : mass x ≤ 1) (ha : Advance s β ω α x y) :
    Prior C (s,β,ω) x y := by
  obtain ⟨hz,hm,hj,hr,hu,hv⟩ := ha
  refine ⟨by simp [hz],hm,hj,?_,hu,hv⟩
  have hx : |(jet x).2.2| ≤ 1 := by
    have h := (max_le_iff.mp hg).1
    linarith [norm_nonneg (jet x).1,norm_nonneg (jet x).2.1]
  have he : s^9 * ((jet x).2.2 - (jet y).2.2) =
      -(α-1) * (s^9 * (jet x).2.2 + 1) := by linarith
  have h1 : s^9 ≤ 1 := pow_le_one₀ hs.le hs'
  have h2 : |s^9 * (jet x).2.2 + 1| ≤ 2 := by
    have hq := abs_add_le (s^9 * (jet x).2.2) 1
    rw [abs_mul,abs_of_pos (pow_pos hs _),abs_one] at hq
    linarith [mul_le_mul_of_nonneg_left hx (pow_pos hs 9).le]
  change _ ≤ C*s
  apply le_of_mul_le_mul_left _ (pow_pos hs 9)
  rw [← abs_of_pos (pow_pos hs 9),← abs_mul,he,abs_mul,abs_neg,abs_of_pos (pow_pos hs 9)]
  calc
    _ ≤ s^10 * C := mul_le_mul
      (hα.trans (pow_le_pow_of_le_one hs.le hs' (by decide))) (h2.trans hc) (abs_nonneg _) (by positivity)
    _ = _ := by ring

def inc (s : ℝ) (x : Record M J) : Three := fun i =>
  s * (W x / width i.succ - U x / width i.castSucc)
def shift (s : ℝ) (x : Record M J) : Three := fun i =>
  s * U x / width i.castSucc

def weightedD (d : V) : V := fun i => width i * d i

def Coordinates (s : ℝ) (x : Record M J) (d : V) : Prop :=
  T x = extend s d (inc s x) (shift s x)

omit [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup J] [NormedSpace ℝ J] in
theorem coord_disp {s : ℝ} (hs : 0 < s) {d : V} (h : Coordinates s x d) :
    weightedD d = s • disp x := by
  funext i
  unfold disp displacement
  rw [show T x = _ from h]
  exact translations (d := d) (U := U x) (V := W x) (b := inc s x) (shift := shift s x)
    hs (fun _ => rfl) (fun _ => rfl) i

structure Expansion (F : Variation M J) (C s : ℝ) (x : Record M J) (d' : V) : Prop where
  height : 0 ≤ H x
  quartic : ‖T x‖^4 ≤ C*(H x + s)
  remainder : ‖err x‖ ≤ C*(‖T x‖^5 + s)
  center : ∃ a b, weightedD d' = aff a b + H x • kappa +
    s • F.output (z x) (jet x) + s • err x

/-- Data required at good depths. The next scalar displacement is obtained
by composing the links, including their two free ends. -/
structure AtDepth (F : Variation M J) (s C : ℝ) (vs : List Visit)
    (f : Tape M J) (d : ℕ → V) (i : ℕ) : Prop where
  circuit : CarryTrace.Circuit (i+1) (layer vs i)
  coord : Coordinates s (f i) (d i)
  expansion : Expansion F C s (f i) (d (i+1))

/-- Uniform statements needed from the estimates for actual orbit segments.
All variables below are indexed forward starting at depth one. -/
structure Estimates (F : Variation M J) (L : ℕ) (C B : ℝ) (p : Rates)
    (vs : List Visit) (f : Tape M J) (d : ℕ → V) : Prop where
  pos : 0 < p.1
  small : p.1 ≤ 1
  large : 2 ≤ C
  clocks : ∃ α, |α-1| ≤ p.1^120 ∧ ∀ i, Advance p.1 p.2.1 p.2.2 α (f i) (f (i+1))
  start : ∀ i < L+2, mass (f i) ≤ 1
  bounded : ∀ i, (∀ j < i, mass (f j) ≤ 1) → 0 < (layer vs i).length → f i ∈ box B
  round : ∀ i, (∀ j ≤ i, mass (f j) ≤ 1) → 0 < (layer vs i).length →
    AtDepth F p.1 C vs f d i

variable {vs : List Visit} {d : ℕ → V} {p : Rates} {B : ℝ}

theorem next_nonempty {i : ℕ} (hpos : 0 < (layer vs i).length)
    (hc : CarryTrace.Circuit (i+1) (layer vs i)) : 0 < (layer vs (i+1)).length := by
  have hn := count (CarryTrace.cyclic hc)
  rw [layer]
  omega

theorem exclude (hp : Safe F L C B p) (hv : 0 < vs.length)
    (h : Estimates F L C B p vs f d) : False := by
  have step (i : ℕ) (hall : ∀ j ≤ i, mass (f j) ≤ 1) :
      0 < (layer vs i).length ∧ AtDepth F p.1 C vs f d i := by
    have hpos : 0 < (layer vs i).length := by
      induction i with
      | zero => exact hv
      | succ i ih =>
        have hi := ih (fun j hj => hall j (by omega))
        exact next_nonempty hi (h.round i (fun j hj => hall j (by omega)) hi).circuit
    exact ⟨hpos,h.round i hall hpos⟩
  have all (k : ℕ) : mass (f k) ≤ 1 := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases ht : k < L+2
      · exact h.start _ ht
      by_contra! hbad
      have before (i : ℕ) (hi : i < k) := step i (fun j hj => ih j (by omega))
      let g := fun i => f (k-i)
      apply hp g
      · intro i _
        refine h.bounded (k-i) (fun j hj => ih j (by omega)) ?_
        by_cases he : k-i < k
        · exact (before _ he).1
        have hj := before (k-1) (by omega)
        rw [show k-i = k-1+1 by omega]
        exact next_nonempty hj.1 hj.2.circuit
      refine ⟨by simpa [g] using hbad.le,?_,?_⟩
      · intro i hi
        obtain ⟨α,hα,ha⟩ := h.clocks
        change Prior C p (f (k-(i+1))) (f (k-i))
        rw [show k-i = k-(i+1)+1 by omega]
        exact prior_of_advance h.pos h.small hα h.large (ih _ (by omega)) (ha _)
      · intro i hi
        let j := k-(i+2)
        have hj := (before j (by unfold j; omega)).2.expansion
        have hy := (before (j+1) (by unfold j; omega)).2.coord
        obtain ⟨a,b,he⟩ := hj.center
        rw [coord_disp h.pos hy] at he
        change Projected F C p.1 (f j) (f (k-(i+1)))
        rw [show k-(i+1) = j+1 by unfold j; omega]
        exact project F h.pos hj.height hj.quartic hj.remainder he
  exact no_cycle hv fun i _ => CarryTrace.cyclic (step i (fun j _ => all j)).2.circuit

#print axioms prior_of_advance
#print axioms exclude
end Closing.Window
