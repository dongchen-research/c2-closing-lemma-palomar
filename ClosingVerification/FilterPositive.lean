module

public import ClosingVerification.FilterTraps
public import ClosingVerification.FilterSwitch

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A local numerical criterion forcing both dwell times to be positive.
The assumptions are estimates at a single arrow, independent of period.
The switch residual is bounded using the preceding and following arrows.
The lower bound at the last mark feeds back into the first mark. -/
namespace Closing.Filtration
open Concrete Homogeneous Function Carry

variable {δ y z t v : ℝ} {n m : ℕ}

def Gate (δ : ℝ) (n : ℕ) (y : ℝ) : Prop :=
  (n = 0 → |y-1| ≤ δ) ∧ (0 < n → |y| ≤ 1/4)

theorem gate_of_steps (hd : δ ≤ 1/64) (y : ℕ → ℝ)
    (h : |y 0-1| ≤ δ) (hs : ∀ i < n, |y (i+1)| ≤ |y i|/10+1/20) :
    Gate δ n (y n) := by
  induction n with
  | zero => exact ⟨fun _ => h, by simp⟩
  | succ n ih =>
      have hi := ih (fun i ht => hs i (by omega))
      have hl : |y n| ≤ 2 := by
        by_cases hn : n = 0
        · obtain ⟨h₁,h₂⟩ := abs_le.mp (hi.1 hn)
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        linarith [hi.2 (by omega)]
      exact ⟨by simp,fun _ => by linarith [hs n (by omega)]⟩

private theorem incompatible (hd : δ ≤ 1/64) (hy : |y-1| ≤ δ) (hz : |z| ≤ 1/4)
    (h : y^2 < 2*z^2+1/16) : False := by
  have h₁ : 9/10 ≤ y := by linarith [(abs_le.mp hy).1]
  have h₂ : z^2 ≤ (1/4:ℝ)^2 :=
    sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
  nlinarith [sq_nonneg (y-9/10)]

theorem classify (hd : δ ≤ 1/64) (hy : Gate δ n y) (hz : Gate δ m z)
    (hp : Pass δ y z t v) :
    (0 < n ∧ 0 < m) ∨ (n = 0 ∧ m = 0 ∧ 3/32 < t ∧ 3/32 < v) := by
  by_cases hn : n = 0
  · by_cases hm : m = 0
    · exact Or.inr ⟨hn,hm,hp.2.2 (hy.1 hn) (hz.1 hm)⟩
    exact (incompatible hd (hy.1 hn) (hz.2 (by omega)) hp.1).elim
  by_cases hm : m = 0
  · exact (incompatible hd (hz.1 hm) (hy.2 (by omega)) hp.2.1).elim
  exact Or.inl ⟨by omega,by omega⟩

variable {X : Type}

/-- Y is the signed P-clock, Z the norm of the Q-clock. L and W are
the norms of the fast coordinates l_P and W_Q. The unneeded values of
a coordinate outside its chart can be assigned arbitrarily. -/
structure Readings (X : Type) where
  Y : X → ℝ
  Z : X → ℝ
  L : X → ℝ
  W : X → ℝ
  t : X → ℝ
  v : X → ℝ

/-- The inequalities use fixed slack. A witness p in the switch clause
is the lifted (h,z,U) in a compact set K, using the actual two clocks. -/
structure ArrowBounds (g : X → X) (r : Regions X) (c : Readings X)
    (G : V → Out) (K : Set V) (δ : ℝ) : Prop where
  mark : ∀ x, r.Legal g x → Marked g r.side x →
    |c.Y (g x)-1| ≤ δ ∧ |c.Z x-1| ≤ δ ∧
    c.t (g x) ≤ 1/32 + 2 * max (-c.v x) 0
  toP : ∀ x, r.Legal g x → r.side (g x) = false → c.L (g x) ≤ δ/4
  fromQ : ∀ x, r.Legal g x → r.side x = true → c.W x ≤ δ/4
  loopP : ∀ x, r.Legal g x → r.side x = false → r.side (g x) = false →
    |c.Y (g x)| ≤ |c.Y x|/10 + 1/20
  loopQ : ∀ x, r.Legal g x → r.side x = true → r.side (g x) = true →
    |c.Z x| ≤ |c.Z (g x)|/10 + 1/20 ∧ -(1/128) ≤ c.v (g x)
  switch : ∀ x, r.Legal g x → r.side x = false → r.side (g x) = true →
    ∃ p ∈ K, p.1 = c.Y x ∧ ‖p.2.1‖ = c.Z (g x) ∧
      ‖G p‖ ≤ c.L x + c.W (g x) + δ/2 ∧
      tin p ≤ c.t x + 1/64 ∧ vout p ≤ c.v (g x) + 1/64

variable {g : X → X} {x : X} {r : Regions X} {c : Readings X}
    {G : V → Out} {K : Set V} {a : Visit} {vs : List Visit}

def FullPiece (g : X → X) (r : Regions X) (x : X) (a : Visit) :=
  Piece g r.side x a ∧ ∀ j, r.Legal g (g^[j] x)

def Positive (a : Visit) : Prop := 0 < a.1 ∧ 0 < a.2

theorem visit_alternatives (ht : Tolerance G K δ) (b : ArrowBounds g r c G K δ)
    (h : FullPiece g r x a) :
    (Positive a ∧ -(1/128) ≤ c.v (g^[duration a] x)) ∨
    (a = (0,0) ∧ 1/16 < c.t (g x) ∧ 1/16 < c.v (g^[duration a] x)) := by
  let u : ℕ → X := fun i => g^[i] x
  have hs (i : ℕ) : g (u i) = u (i+1) := (iterate_succ_apply' g i x).symm
  obtain ⟨hp,hl⟩ := h
  have hy : Gate δ a.1 (c.Y (u (a.1+1))) := by
    refine gate_of_steps ht.2.1 (fun i => c.Y (u (i+1))) (b.mark x (hl 0) hp.start).1 ?_
    intro i hi
    have ht' : r.side (g (u (i+1))) = false := by rw [hs]; exact hp.p _ (by omega)
    have l := b.loopP _ (hl (i+1)) (hp.p _ hi.le) ht'
    change |c.Y (g (u (i+1)))| ≤ _ at l
    rwa [hs] at l
  have hz : Gate δ a.2 (c.Z (u (a.1+2))) := by
    let z := fun j => c.Z (u (a.1+2+(a.2-j)))
    have h₀ : |z 0-1| ≤ δ := (b.mark _ (hl (duration a)) hp.finish).2.1
    have hr : ∀ i < a.2, |z (i+1)| ≤ |z i|/10 + 1/20 := by
      intro i hi
      let j := a.2-(i+1)
      have hj : j+1 = a.2-i := by unfold j; omega
      have hn : g (u (a.1+2+j)) = u (a.1+2+(a.2-i)) := by
        rw [hs,← hj,Nat.add_assoc (a.1+2) j 1]
      have hq : r.side (g (u (a.1+2+j))) = true := by rw [hn]; exact hp.q _ (by omega)
      have l := (b.loopQ _ (hl (a.1+2+j)) (hp.q j (by unfold j; omega)) hq).1
      change _ ≤ |c.Z (g (u (a.1+2+j)))|/10 + 1/20 at l
      rwa [hn] at l
    simpa only [z,Nat.sub_self,Nat.add_zero] using gate_of_steps ht.2.1 z h₀ hr
  have pstep : r.side (g (u a.1)) = false := by rw [hs]; exact hp.p _ le_rfl
  have qstep : r.side (g (u (a.1+1))) = true := by rw [hs]; exact hp.q 0 (by omega)
  have hl' := b.toP _ (hl a.1) pstep
  have hw' := b.fromQ _ (hl (a.1+2)) (hp.q 0 (by omega))
  obtain ⟨p,hk,h1,h2,hg,h3,h4⟩ := b.switch _ (hl (a.1+1)) (hp.p _ le_rfl) qstep
  change c.L (g (u a.1)) ≤ _ at hl'
  rw [hs] at hl'
  change ‖p.2.1‖ = c.Z (g (u (a.1+1))) at h2
  rw [hs] at h2
  change ‖G p‖ ≤ c.L (u (a.1+1)) + c.W (g (u (a.1+1))) + δ/2 at hg
  rw [hs] at hg
  change c.W (u (a.1+2)) ≤ _ at hw'
  have hpass := ht.2.2 p hk (by linarith)
  rw [h1,h2] at hpass
  rcases classify ht.2.1 hy hz hpass with ⟨hn,hm⟩ | ⟨hn,hm,ht',hv'⟩
  · let j := a.1+2+(a.2-1)
    have he : g (u j) = g^[duration a] x := by
      rw [hs,show j+1 = duration a by unfold duration j; omega]
    have hq : r.side (g (u j)) = true := by rw [he]; exact hp.finish.1
    have hv := (b.loopQ _ (hl j) (hp.q (a.2-1) (by omega)) hq).2
    change -(1/128) ≤ c.v (g (u j)) at hv
    rw [he] at hv
    exact Or.inl ⟨⟨hn,hm⟩,hv⟩
  · have he : a = (0,0) := Prod.ext hn hm
    subst a
    change tin p ≤ c.t (g x) + 1/64 at h3
    change vout p ≤ c.v (g^[duration (0,0)] x) + 1/64 at h4
    exact Or.inr ⟨rfl,by linarith,by linarith⟩

theorem after_visit (ht : Tolerance G K δ) (b : ArrowBounds g r c G K δ)
    (h : FullPiece g r x a) : -(1/128) ≤ c.v (g^[duration a] x) := by
  rcases visit_alternatives ht b h with ⟨_,h'⟩ | ⟨_,_,h'⟩
  · exact h'
  · linarith

theorem last_mark (ht : Tolerance G K δ) (b : ArrowBounds g r c G K δ)
    (h : Along g (FullPiece g r) x vs) (hn : vs ≠ []) :
    -(1/128) ≤ c.v (g^[elapsed vs] x) := by
  induction vs generalizing x with
  | nil => contradiction
  | cons v vs ih =>
      rw [elapsed,Nat.add_comm,iterate_add_apply]
      by_cases hh : vs = []
      · subst vs
        exact after_visit ht b h.1
      exact ih h.2 hh

theorem positive_from_mark (ht : Tolerance G K δ) (b : ArrowBounds g r c G K δ)
    (h : Along g (FullPiece g r) x vs) (hv : -(1/128) ≤ c.v x) : ∀ a ∈ vs, Positive a := by
  induction vs generalizing x with
  | nil => simp
  | cons a vs ih =>
      have hmax : max (-c.v x) 0 ≤ 1/128 := max_le (by linarith) (by norm_num)
      have hm := (b.mark x (h.1.2 0) h.1.1.start).2.2
      have ha : Positive a := by
        rcases visit_alternatives ht b h.1 with ⟨hp,_⟩ | ⟨_,ht',_⟩
        · exact hp
        · linarith
      exact List.forall_mem_cons.mpr ⟨ha,ih h.2 (after_visit ht b h.1)⟩

theorem positive_cycle (ht : Tolerance G K δ) (b : ArrowBounds g r c G K δ)
    (h : Along g (FullPiece g r) x vs) (hn : vs ≠ []) (hp : g^[elapsed vs] x = x) :
    ∀ a ∈ vs, Positive a := by
  have hv := last_mark ht b h hn
  rw [hp] at hv
  exact positive_from_mark ht b h hv

#print axioms visit_alternatives
#print axioms positive_cycle
end Closing.Filtration

