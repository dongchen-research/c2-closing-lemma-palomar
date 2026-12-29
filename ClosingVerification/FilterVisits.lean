module

public import ClosingVerification.ClosingCore
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Iterate

@[expose] public section
/-! A periodic itinerary in the two strips. The input x of a visit is
immediately before its mark. Thus each stored pair (n,m) accounts for
M P^n S Q^m, and ends at the next mark. The labels start with Q=true
and P=false. A list, rather than a set, retains every repeated visit. -/

namespace Closing.Filtration
open Carry
variable {X : Type}

def duration (v : Visit) : ℕ := v.1 + 2 + v.2

def elapsed : List Visit → ℕ
  | [] => 0
  | v :: vs => duration v + elapsed vs

def Marked (g : X → X) (side : X → Bool) (x : X) :=
  side x = true ∧ side (g x) = false

/-- All steps from a mark up to, but excluding, the next mark. The
switch occurs at iterate n+1, and its target is iterate n+2. -/
structure Piece (g : X → X) (side : X → Bool) (x : X) (v : Visit) : Prop where
  start : Marked g side x
  p : ∀ j ≤ v.1, side (g^[j+1] x) = false
  q : ∀ j ≤ v.2, side (g^[v.1+2+j] x) = true
  finish : Marked g side (g^[duration v] x)

/-- The point at any occurrence is its actual iterate, including when
a period used to produce the list is not the least period. -/
def Along (g : X → X) (A : X → Visit → Prop) (x : X) : List Visit → Prop
  | [] => True
  | v :: vs => A x v ∧ Along g A (g^[duration v] x) vs

variable {g : X → X} {side : X → Bool} {x : X} {N : ℕ}

theorem Along.at_prefix {A : X → Visit → Prop} {u vs : List Visit} {v : Visit}
    (h : Along g A x (u ++ v :: vs)) : A (g^[elapsed u] x) v := by
  induction u generalizing x with
  | nil => exact h.1
  | cons w u ih =>
      rw [elapsed,Nat.add_comm,Function.iterate_add_apply]
      exact ih h.2

theorem Along.mono {A B : X → Visit → Prop} {vs : List Visit}
    (h : Along g A x vs) (f : ∀ y v, A y v → B y v) : Along g B x vs := by
  induction vs generalizing x with
  | nil => trivial
  | cons v vs ih => exact ⟨f x v h.1, ih h.2⟩

theorem Along.restrict_orbit {A : X → Visit → Prop} {vs : List Visit}
    (h : Along g A x vs) (P : X → Prop) (hp : ∀ i, P (g^[i] x)) :
    Along g (fun y v => A y v ∧ ∀ j, P (g^[j] y)) x vs := by
  induction vs generalizing x with
  | nil => trivial
  | cons v vs ih =>
      refine ⟨⟨h.1,hp⟩, ih h.2 (fun j => ?_)⟩
      rw [← Function.iterate_add_apply]
      exact hp _

theorem next_piece (hs : Marked g side x) (he : Marked g side (g^[N] x)) (hn : 0 < N) :
    ∃ v, duration v ≤ N ∧ Piece g side x v := by
  have hN : 2 ≤ N := by
    by_contra h
    have h' := he.1
    rw [show N = 1 by omega,Function.iterate_one,hs.2] at h'
    contradiction
  have hex : ∃ i : ℕ, side (g^[i+2] x) = true :=
    ⟨N-2,by rw [show N-2+2 = N by omega]; exact he.1⟩
  let i := Nat.find hex
  have hi : side (g^[i+2] x) = true := Nat.find_spec hex
  have hmin : i ≤ N-2 := Nat.find_min' hex (by
    rw [show N-2+2 = N by omega]; exact he.1)
  have hlead : ∀ j ≤ i, side (g^[j+1] x) = false := by
    intro j hj
    cases j with
    | zero => exact hs.2
    | succ k =>
        have hnot : side (g^[k+2] x) ≠ true := Nat.find_min hex (show k < i by omega)
        exact Bool.eq_false_iff.mpr hnot
  have hw : side (g^[i+2+(N-(i+2))+1] x) = false := by
    rw [show i+2+(N-(i+2))+1 = N+1 by omega,Function.iterate_succ_apply']
    exact he.2
  have hend : ∃ m : ℕ, side (g^[i+2+m+1] x) = false := ⟨_,hw⟩
  let m := Nat.find hend
  have hm : side (g^[i+2+m+1] x) = false := Nat.find_spec hend
  have hmin' : m ≤ N-(i+2) := Nat.find_min' hend hw
  have htail : ∀ j ≤ m, side (g^[i+2+j] x) = true := by
    intro j hj
    cases j with
    | zero => exact hi
    | succ k =>
        have hnot : side (g^[i+2+k+1] x) ≠ false :=
          Nat.find_min hend (show k < m by omega)
        rw [show i+2+k.succ = i+2+k+1 by omega]
        by_contra hf
        exact hnot (Bool.eq_false_iff.mpr hf)
  rw [Function.iterate_succ_apply'] at hm
  exact ⟨(i,m), show i+2+m ≤ N by omega, hs,hlead,htail,htail m le_rfl,hm⟩

theorem decompose (hs : Marked g side x) (he : Marked g side (g^[N] x)) :
    ∃ vs, elapsed vs = N ∧ Along g (Piece g side) x vs := by
  induction N using Nat.strongRecOn generalizing x with
  | ind N ih =>
      by_cases hz : N = 0
      · exact ⟨[],hz.symm,trivial⟩
      obtain ⟨v,hv,hp⟩ := next_piece hs he (Nat.pos_of_ne_zero hz)
      have hpos : 0 < duration v := by unfold duration; omega
      have hr : Marked g side (g^[N-duration v] (g^[duration v] x)) := by
        rw [← Function.iterate_add_apply,Nat.sub_add_cancel hv]
        exact he
      obtain ⟨vs,ht,hu⟩ := ih (N-duration v) (by omega) hp.finish hr
      exact ⟨v::vs, by rw [elapsed,ht,Nat.add_sub_of_le hv],hp,hu⟩

theorem Piece.next_only {v : Visit} (h : Piece g side x v) {i : ℕ}
    (hi : 0 < i) (he : i < duration v) : ¬ Marked g side (g^[i] x) := by
  intro hh
  unfold duration at he
  by_cases h' : i ≤ v.1+1
  · have hp := h.p (i-1) (by omega)
    rw [show i-1+1 = i by omega,hh.1] at hp
    contradiction
  have hq := h.q (i+1-(v.1+2)) (by omega)
  rw [show v.1+2+(i+1-(v.1+2)) = i+1 by omega,Function.iterate_succ_apply',hh.2] at hq
  contradiction

#print axioms decompose
#print axioms Piece.next_only
end Closing.Filtration

