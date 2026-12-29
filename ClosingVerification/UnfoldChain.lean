module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Choose

@[expose] public section
/-! Exact lengths and two-sided extendibility of runs between marked points.
The level index n starts at 0 for a single mark. The depth of its joining
passage to the next child is n+1. A marked edge counts the initial mark
and omits the terminal mark, as in Section 6. -/

namespace Closing.Unfold

/-- One mark followed by P^(n+1) S Q^(n+1). -/
def gap (n : ℕ) := 2*n+4

/-- Number of iterates from the first mark to the last within a block. -/
def span : ℕ → ℕ
  | 0 => 0
  | n+1 => 4 * span n + 3 * gap n

def returnTime (n : ℕ) := span n + gap n

/-- Offset of the distinguished mark in units of marked edges. -/
def offset : ℕ → ℕ
  | 0 => 0
  | n+1 => 4^n + offset n

/-- The same offset in actual iterates. -/
def delay : ℕ → ℕ
  | 0 => 0
  | n+1 => returnTime n + delay n

theorem offset_eq (n : ℕ) : 3 * offset n + 1 = 4^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [offset,Nat.pow_succ]; omega

theorem delay_eq (n : ℕ) : 3 * delay n = span n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [delay,returnTime,span]; omega

theorem returnTime_succ (n : ℕ) : returnTime (n+1) = 4*returnTime n+2 := by
  simp only [returnTime,span,gap]
  omega

theorem returnTime_eq (n : ℕ) : 3 * returnTime n + 2 = 14 * 4^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [returnTime_succ,Nat.pow_succ]; omega

theorem returnTime_formula (n : ℕ) : returnTime n = (14 * 4^n - 2) / 3 := by
  rw [← returnTime_eq]
  omega

variable {Z X : Type}

/-- A relation at a joining passage, before checking that the local
equations describe the global map. -/
abbrev Step (Z : Type) := ℕ → Z → Z → Prop

/-- A finite run records both the number of marked edges and the total
number of iterates. -/
inductive Chain (R : Step Z) : ℕ → ℕ → Z → Z → Prop where
  | refl (x : Z) : Chain R 0 0 x x
  | one {n : ℕ} {x y : Z} (h : R n x y) : Chain R 1 (gap n) x y
  | add {i j t u : ℕ} {x y z : Z} :
      Chain R i t x y → Chain R j u y z → Chain R (i+j) (t+u) x z

variable {R : Step Z} {x y z : Z} {i j t u : ℕ}

theorem Chain.cast (h : Chain R i t x y) (hi : i = j) (ht : t = u) :
    Chain R j u x y := hi ▸ ht ▸ h

/-- A left ray ends at x. -/
def Past (R : Step Z) (x : Z) :=
  ∃ p : ℕ → Z, p 0 = x ∧ ∀ n, ∃ j, R j (p (n+1)) (p n)

/-- A right ray starts at x. -/
def Future (R : Step Z) (x : Z) :=
  ∃ p : ℕ → Z, p 0 = x ∧ ∀ n, ∃ j, R j (p n) (p (n+1))

theorem Past.extend (p : Past R x) (h : Chain R i t x y) : Past R y := by
  induction h with
  | refl => exact p
  | @one n x y h =>
      obtain ⟨a,rfl,ha⟩ := p
      refine ⟨fun j => Nat.casesOn j y a, rfl, ?_⟩
      intro j
      cases j with
      | zero => exact ⟨n,h⟩
      | succ k => exact ha k
  | add _ _ left right => exact right (left p)

theorem Future.extend (p : Future R y) (h : Chain R i t x y) : Future R x := by
  induction h with
  | refl => exact p
  | @one n x y h =>
      obtain ⟨a,rfl,ha⟩ := p
      refine ⟨fun j => Nat.casesOn j x a, rfl, ?_⟩
      intro j
      cases j with
      | zero => exact ⟨n,h⟩
      | succ k => exact ha k
  | add _ _ left right => exact left (right p)

theorem Chain.zero (h : Chain R i t x y) (hi : i = 0) : x = y := by
  induction h with
  | refl => rfl
  | one => contradiction
  | add _ _ left right => exact (left (by omega)).trans (right (by omega))

theorem Chain.snoc (h : Chain R i t x y) (hi : 0 < i) :
    ∃ z m a l, Chain R m a x z ∧ R l z y := by
  induction h with
  | refl => contradiction
  | @one n x y h => exact ⟨x,0,0,n,.refl _,h⟩
  | @add i j a b x y z h g left right =>
      by_cases hj : j = 0
      · rw [← g.zero hj]
        exact left (by omega)
      obtain ⟨p,m,u,l,hp,r⟩ := right (by omega)
      exact ⟨p,i+m,a+u,l,h.add hp,r⟩

theorem Chain.cons (h : Chain R i t x y) (hi : 0 < i) :
    ∃ z m a l, R l x z ∧ Chain R m a z y := by
  induction h with
  | refl => contradiction
  | @one n x y h => exact ⟨y,0,0,n,h,.refl _⟩
  | @add i j a b x y z h g left right =>
      by_cases hi' : i = 0
      · rw [h.zero hi']
        exact right (by omega)
      obtain ⟨p,m,u,l,r,hp⟩ := left (by omega)
      exact ⟨p,m+j,u+b,l,r,hp.add g⟩

theorem past_of_nesting (a : ℕ → Z)
    (h : ∀ n, ∃ m t, 0 < m ∧ Chain R m t (a (n+1)) (a n)) (k : ℕ) :
    Past R (a k) := by
  let S := {y : Z // ∃ l m v, Chain R m v (a l) y}
  have extend (y : S) : ∃ z : S, ∃ l, R l z.val y.val := by
    obtain ⟨n,m,v,hv⟩ := y.property
    obtain ⟨j,b,hj,hb⟩ := h n
    obtain ⟨z,i,u,l,hz,r⟩ := (hb.add hv).snoc (by omega)
    exact ⟨⟨z,n+1,i,u,hz⟩,l,r⟩
  choose g hg using extend
  let x : S := ⟨a k,k,0,0,.refl _⟩
  refine ⟨fun n => (g^[n] x).val,rfl,?_⟩
  intro n
  dsimp only
  rw [Function.iterate_succ_apply']
  exact hg _

theorem future_of_nesting (a : ℕ → Z)
    (h : ∀ n, ∃ m t, 0 < m ∧ Chain R m t (a n) (a (n+1))) (k : ℕ) :
    Future R (a k) := by
  let S := {y : Z // ∃ l m v, Chain R m v y (a l)}
  have extend (y : S) : ∃ z : S, ∃ l, R l y.val z.val := by
    obtain ⟨n,m,v,hv⟩ := y.property
    obtain ⟨j,b,hj,hb⟩ := h n
    obtain ⟨z,i,u,l,r,hz⟩ := (hv.add hb).cons (by omega)
    exact ⟨⟨z,n+1,i,u,hz⟩,l,r⟩
  choose g hg using extend
  let x : S := ⟨a k,k,0,0,.refl _⟩
  refine ⟨fun n => (g^[n] x).val,rfl,?_⟩
  intro n
  dsimp only
  rw [Function.iterate_succ_apply']
  exact hg _

/-- Agreement is required only on single edges of complete solutions. -/
def Agrees (R : Step Z) (f : X → X) (read : Z → X) : Prop :=
  ∀ n a b, R n a b → Past R a → Future R b → f^[gap n] (read a) = read b

theorem Chain.realize {f : X → X} {read : Z → X}
    (h : Chain R i t x y) (ha : Agrees R f read) (p : Past R x) (q : Future R y) :
    f^[t] (read x) = read y := by
  induction h with
  | refl => rfl
  | one r => exact ha _ _ _ r p q
  | @add i j t u x y z h g left right =>
      rw [Nat.add_comm t u, Function.iterate_add_apply, left p (q.extend g), right (p.extend h) q]

#print axioms Chain.realize
#print axioms past_of_nesting
#print axioms future_of_nesting
end Closing.Unfold

