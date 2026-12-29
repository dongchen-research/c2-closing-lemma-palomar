module

public import ClosingVerification.UnfoldChain

@[expose] public section
/-! From joins at consecutive children to exact orbit segments.
Only the three local joining relations are supplied at each parent.
The number of marks, the elapsed time, and the two infinite tails are
derived from the ordered child structure. -/
namespace Closing.Unfold

abbrev Digit := Fin 4

/-- Different digits may have different parameter domains. A parameter
specifies a whole link, including the two free end variables. -/
structure Tree (D : Digit → Type) (Z : Type) where
  mark : ∀ e, D e → Z
  child : ℕ → ∀ e, D e → ∀ j, D j

namespace Tree
variable {D : Digit → Type} {Z X : Type} (T : Tree D Z)

def first : ℕ → ∀ e, D e → Z
  | 0, e, w => T.mark e w
  | n+1, e, w => first n 0 (T.child n e w 0)

def last : ℕ → ∀ e, D e → Z
  | 0, e, w => T.mark e w
  | n+1, e, w => last n 3 (T.child n e w 3)

def focus : ℕ → ∀ e, D e → Z
  | 0, e, w => T.mark e w
  | n+1, e, w => focus n 1 (T.child n e w 1)

def Joins (R : Step Z) : Prop :=
  ∀ n e (w : D e) (i j : Digit), j.val = i.val + 1 →
    R n (T.last n i (T.child n e w i)) (T.first n j (T.child n e w j))

variable {R : Step Z} (h : T.Joins R)

include h

/-- A level n+1 block spans 4^n marks, from the first to the last. -/
theorem whole (n : ℕ) (e : Digit) (w : D e) :
    Chain R (4^n-1) (span n) (T.first n e w) (T.last n e w) := by
  induction n generalizing e w with
  | zero => exact .refl _
  | succ n ih =>
      let c := T.child n e w
      have a := (ih 0 (c 0)).add (.one (h n e w 0 1 rfl))
      have b := (ih 1 (c 1)).add (.one (h n e w 1 2 rfl))
      have d := (ih 2 (c 2)).add (.one (h n e w 2 3 rfl))
      have hd := ((a.add b).add d).add (ih 3 (c 3))
      rw [first,last,span,Nat.pow_succ]
      exact hd.cast (by have := offset_eq n; omega) (by omega)

/-- Prefix preceding child 1. -/
theorem left_run (n : ℕ) (e : Digit) (w : D e) :
    Chain R (4^n) (returnTime n) (T.first (n+1) e w) (T.first n 1 (T.child n e w 1)) := by
  rw [first]
  exact ((T.whole h n 0 (T.child n e w 0)).add (.one (h n e w 0 1 rfl))).cast
    (by have := offset_eq n; omega) rfl

/-- Suffix following child 2. -/
theorem far_right (n : ℕ) (e : Digit) (w : D e) :
    Chain R (4^n) (returnTime n) (T.last n 2 (T.child n e w 2)) (T.last (n+1) e w) := by
  rw [last]
  exact ((Chain.one (h n e w 2 3 rfl)).add (T.whole h n 3 (T.child n e w 3))).cast
    (by have := offset_eq n; omega) (by rw [returnTime,Nat.add_comm])

/-- Suffix following child 1. -/
theorem right_run (n : ℕ) (e : Digit) (w : D e) :
    Chain R (2*4^n) (2*returnTime n)
      (T.last n 1 (T.child n e w 1)) (T.last (n+1) e w) := by
  have a := (Chain.one (h n e w 1 2 rfl)).add (T.whole h n 2 (T.child n e w 2))
  exact (a.add (T.far_right h n e w)).cast
    (by have := offset_eq n; omega) (by rw [returnTime]; omega)

/-- The all-ones mark sits at the same offset in each sibling. -/
theorem split_run (n : ℕ) (e : Digit) (w : D e) :
    Chain R (offset n) (delay n) (T.first n e w) (T.focus n e w) ∧
    Chain R (2*offset n) (2*delay n) (T.focus n e w) (T.last n e w) := by
  induction n generalizing e w with
  | zero => exact ⟨.refl _,.refl _⟩
  | succ n ih =>
      obtain ⟨l,r⟩ := ih 1 (T.child n e w 1)
      rw [focus,offset,delay]
      exact ⟨(T.left_run h n e w).add l,
        (r.add (T.right_run h n e w)).cast (by omega) (by omega)⟩

theorem between (n : ℕ) (e : Digit) (w : D e) :
    Chain R (4^n) (returnTime n) (T.focus n 1 (T.child n e w 1))
      (T.focus n 2 (T.child n e w 2)) := by
  have l := (T.split_run h n 1 (T.child n e w 1)).2
  have r := (T.split_run h n 2 (T.child n e w 2)).1
  exact ((l.add (.one (h n e w 1 2 rfl))).add r).cast
    (by have := offset_eq n; omega)
    (by have := delay_eq n; rw [returnTime]; omega)

def branchMap (n : ℕ) (w : D 1) := T.child n 1 w 1

variable {w : ℕ → D 1} (hw : ∀ k, T.branchMap k (w (k+1)) = w k)

include hw

theorem left_ray (k : ℕ) : Past R (T.first k 1 (w k)) := by
  refine past_of_nesting (fun n => T.first n 1 (w n)) ?_ k
  intro n
  refine ⟨4^n,returnTime n, by have := offset_eq n; omega,?_⟩
  have a := T.left_run h n 1 (w (n+1))
  rw [show T.child n 1 (w (n+1)) 1 = w n from hw n] at a
  exact a

theorem right_ray (k : ℕ) : Future R (T.last k 1 (w k)) := by
  refine future_of_nesting (fun n => T.last n 1 (w n)) ?_ k
  intro n
  refine ⟨2*4^n,2*returnTime n, by have := offset_eq n; omega,?_⟩
  have a := T.right_run h n 1 (w (n+1))
  rw [show T.child n 1 (w (n+1)) 1 = w n from hw n] at a
  exact a

omit h in
theorem same_mark (n : ℕ) : T.focus n 1 (w n) = T.mark 1 (w 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [focus,show T.child n 1 (w (n+1)) 1 = w n from hw n,ih]

/-- Realize the return between the corresponding marks in the two
middle children. The joining equations need to hold globally only for
extended solutions that can be continued in both time directions. -/
theorem orbit_hit {f : X → X} {read : Z → X} (ha : Agrees R f read) (n : ℕ) :
    f^[returnTime n] (read (T.mark 1 (w 0))) =
      read (T.focus n 2 (T.child n 1 (w (n+1)) 2)) := by
  have hm := T.between h n 1 (w (n+1))
  rw [show T.child n 1 (w (n+1)) 1 = w n from hw n] at hm
  have hp := (T.left_ray h hw n).extend (T.split_run h n 1 (w n)).1
  have hq := ((T.right_ray h hw (n+1)).extend (T.far_right h n 1 (w (n+1)))).extend
    (T.split_run h n 2 (T.child n 1 (w (n+1)) 2)).2
  rw [← T.same_mark hw n]
  exact hm.realize ha hp hq

#print axioms whole
#print axioms between
#print axioms orbit_hit
end Tree
end Closing.Unfold

