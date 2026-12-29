module

public import ClosingVerification.DigitsReal
public import ClosingVerification.Quadrics

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Two consecutive depths of an itinerary. The entries in a scalar pair
are the observation and its normalized interval coordinate. -/
namespace Closing.CarryTrace
open Carry DigitsReal Quadrics

abbrev Pair := ℝ × ℝ
abbrev Label := Fin 4 × Fin 4

def Low (x y : ℝ) : Prop :=
  ∃ d : Kind, |x - X₀ d| ≤ 1 / 32 ∧ |y - Y₀ d| ≤ 1 / 32

def Ends (x y : ℝ) : Prop := |x - 1| ≤ 1/32 ∧ |y| ≤ 1/32

def Passage (k : ℕ) (v : Visit) (x y : Pair) : Prop :=
  if high k v then
    Ends x.1 y.1 ∧ (if high (k+1) v then Ends x.2 y.2 else Low x.2 y.2)
  else
    Low x.1 y.1 ∧ ∃ e, |x.2 - digit e| ≤ 1/32 ∧ |y.2 - digit e| ≤ 1/32

def Link (y z : Pair) : Prop := |y.1 - z.1| ≤ 1/32 ∧ |y.2 - z.2| ≤ 1/32

inductive Strip (k : ℕ) : Pair → List Visit → Pair → Prop
  | nil (x : Pair) : Strip k x [] x
  | cons {x y z t v vs} : Passage k v x y → Link y z → Strip k z vs t →
      Strip k x (v :: vs) t

def Circuit (k : ℕ) (vs : List Visit) : Prop := ∃ t, Strip k t vs t

def Near (x : Pair) (a : Label) : Prop :=
  |x.1 - digit a.1| ≤ 1/32 ∧ |x.2 - digit a.2| ≤ 1/32

def Jump (k : ℕ) (a : Label) (v : Visit) (b : Label) : Prop :=
  Step k a.1 v b.1 ∧ (if high k v then Step (k+1) a.2 v b.2 else a.2 = b.2)

inductive Word (k : ℕ) : Label → List Visit → Label → Prop
  | nil (a : Label) : Word k a [] a
  | cons {a b c v vs} : Jump k a v b → Word k b vs c → Word k a (v :: vs) c

variable {x y z : Pair} {k : ℕ} {v : Visit} {vs : List Visit} {a b c : Label}

private theorem same {i j : Fin 4} {x y : ℝ} (hi : |x - digit i| ≤ 1/32)
    (hj : |y - digit j| ≤ 1/32) (hc : |x-y| ≤ 1/32) : i = j := by
  have hd : |digit i - digit j| ≤ 3/32 := by
    rw [abs_le] at *
    constructor <;> linarith
  by_contra h
  linarith [DigitsReal.digit_sep i j h]

theorem same_label (ha : Near y a) (hb : Near z b) (hc : Link y z) : a = b :=
  Prod.ext (same ha.1 hb.1 hc.1) (same ha.2 hb.2 hc.2)

private theorem low_reading {x y : ℝ} (h : Low x y) :
    ∃ i j : Fin 4, |x - digit i| ≤ 1 / 32 ∧ |y - digit j| ≤ 1 / 32 ∧
      j.val = i.val + 1 := by
  obtain ⟨d,hx,hy⟩ := h
  exact ⟨d.castSucc,d.succ,hx,hy,rfl⟩

private theorem read_pair {x y : ℝ}
    (h : if high k v then Ends x y else Low x y) :
    ∃ i j : Fin 4, |x - digit i| ≤ 1 / 32 ∧ |y - digit j| ≤ 1 / 32 ∧ Step k i v j := by
  cases hv : high k v with
  | false => simpa [Step,hv] using low_reading (x := x) (y := y) (by simpa [hv] using h)
  | true =>
    have he : Ends x y := by simpa [hv] using h
    exact ⟨3,0,by simpa [digit] using he.1,by simpa [digit] using he.2,by simp [Step,hv]⟩

theorem passage_labels (h : Passage k v x y) :
    ∃ a b, Near x a ∧ Near y b ∧ Jump k a v b := by
  obtain ⟨i,j,hx,hy,hs⟩ := read_pair (k := k) (v := v) (x := x.1) (y := y.1)
    (by unfold Passage at h; split at h <;> simp_all)
  unfold Passage at h
  split at h
  next hv =>
    obtain ⟨e,f,he,hf,ht⟩ := read_pair h.2
    exact ⟨(i,e),(j,f),⟨hx,he⟩,⟨hy,hf⟩,hs,by simpa [hv] using ht⟩
  next hv =>
    obtain ⟨e,he,hf⟩ := h.2
    exact ⟨(i,e),(j,e),⟨hx,he⟩,⟨hy,hf⟩,hs,by simp [hv]⟩

theorem strip_word {t : Pair} (h : Strip k x vs t) (ht : Near t a) :
    ∃ b, Near x b ∧ Word k b vs a := by
  induction h with
  | nil => exact ⟨a,ht,.nil _⟩
  | cons hp hl _ ih =>
    obtain ⟨b,c,hb,hc,hj⟩ := passage_labels hp
    obtain ⟨d,hd,hw⟩ := ih ht
    have he := same_label hc hd hl
    subst d
    exact ⟨b,hb,.cons hj hw⟩

theorem circuit_word (h : Circuit k vs) : ∃ a, Word k a vs a := by
  obtain ⟨x,h⟩ := h
  cases vs with
  | nil => exact ⟨(0,0),.nil _⟩
  | cons v vs =>
    have start : ∃ a, Near x a := by
      cases h with
      | cons hp _ _ =>
        obtain ⟨a,_,ha,_⟩ := passage_labels hp
        exact ⟨a,ha⟩
    obtain ⟨a,ha⟩ := start
    obtain ⟨b,hb,hw⟩ := strip_word h ha
    have he := same_label hb ha (by simp [Link])
    subst b
    exact ⟨a,hw⟩

theorem walks (h : Word k a vs b) :
    Walk k a.1 vs b.1 ∧ Walk (k+1) a.2 (vs.filter (high k)) b.2 := by
  induction h with
  | nil => exact ⟨.nil _,.nil _⟩
  | @cons a b c v vs hj _ ih =>
    refine ⟨.cons hj.1 ih.1,?_⟩
    have hs := hj.2
    cases hv : high k v with
    | false => simp [hv] at hs ⊢; rw [hs]; exact ih.2
    | true => simp [hv] at hs ⊢; exact .cons hs ih.2

theorem cyclic (h : Circuit k vs) : Cyclic k vs := by
  obtain ⟨a,ha⟩ := circuit_word h
  exact ⟨a.1,(walks ha).1⟩

theorem next_cyclic (h : Circuit k vs) : Cyclic (k+1) (vs.filter (high k)) := by
  obtain ⟨a,ha⟩ := circuit_word h
  exact ⟨a.2,(walks ha).2⟩

theorem two_counts (h : Circuit k vs) :
    vs.length = 16 * ((vs.filter (high k)).filter (high (k+1))).length := by
  have ha := count (cyclic h)
  have hb := count (next_cyclic h)
  omega

def code (a : Label) : ℕ := a.1.val + 4*a.2.val

theorem jump_code (h : Jump k a v b) :
    code b = (code a + 1) % 16 := by
  unfold Jump Step at h
  unfold code
  cases h1 : high k v <;> cases h2 : high (k+1) v <;> simp [h1,h2] at h <;> omega

theorem word_append {ws : List Visit} (h : Word k a vs b) (g : Word k b ws c) :
    Word k a (vs ++ ws) c := by
  induction h with
  | nil => exact g
  | cons hj _ ih => exact .cons hj (ih g)

/-- Moving the cut by n occurrences. This retains multiplicities. -/
theorem recut (h : Word k a vs a) (n : ℕ) (hn : n ≤ vs.length) :
    ∃ l r b, vs = l ++ r ∧ l.length = n ∧ Word k a l b ∧ Word k b r a ∧
      code b = (code a + n) % 16 := by
  induction n with
  | zero =>
    refine ⟨[],vs,a,rfl,rfl,.nil _,h,?_⟩
    unfold code
    omega
  | succ n ih =>
    obtain ⟨l,r,b,he,hl,hu,hv,hc⟩ := ih (by omega)
    cases hv with
    | nil => simp [he,hl] at hn
    | @cons _ c _ v ws hj hw =>
      refine ⟨l ++ [v],ws,c,?_,?_,word_append hu (.cons hj (.nil _)),hw,?_⟩
      · simp [he]
      · simp [hl]
      · rw [jump_code hj,hc]; omega

theorem all_types (h : Circuit k vs) (hp : 0 < vs.length) (u : Label) :
    ∃ l r, vs = l ++ r ∧ Word k u (r ++ l) u := by
  obtain ⟨a,hw⟩ := circuit_word h
  have hc := two_counts h
  let n := (code u + 16 - code a) % 16
  obtain ⟨l,r,b,he,_,hu,hv,hb⟩ := recut hw n (by unfold n; omega)
  have eq : b = u := by
    unfold n code at hb
    apply Prod.ext <;> apply Fin.ext <;> omega
  subst b
  exact ⟨l,r,he,word_append hv hu⟩

#print axioms all_types
#print axioms cyclic
#print axioms next_cyclic
#print axioms two_counts
end Closing.CarryTrace

