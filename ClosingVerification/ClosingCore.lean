module

public import Init

@[expose] public section
/-!
Counting carries in a finite cyclic list.

A visit records two dwell times. The list counts occurrences, so repeated
pairs must be kept. At depth k, a visit is high if both times exceed k.
The geometric input is a cyclic labeling at each nonempty level. The
lemmas below derive the counting identity and a finite obstruction.
-/

namespace Carry

abbrev Visit := Nat × Nat

def high (k : Nat) (v : Visit) : Bool := decide (k < v.1 ∧ k < v.2)

/-- Low visits advance one digit. High visits carry from 3 to 0. -/
def Step (k : Nat) (a : Fin 4) (v : Visit) (b : Fin 4) : Prop :=
  if high k v then a.val = 3 ∧ b.val = 0 else b.val = a.val + 1

/-- A walk includes its starting and terminal digits. -/
inductive Walk (k : Nat) : Fin 4 → List Visit → Fin 4 → Prop where
  | nil (a) : Walk k a [] a
  | cons {a b c v vs} : Step k a v b → Walk k b vs c → Walk k a (v :: vs) c

def Cyclic (k : Nat) (vs : List Visit) : Prop := ∃ a, Walk k a vs a

/-- The two endpoint digits account for the boundary terms of an open walk. -/
theorem balance {k : Nat} {a b : Fin 4} {vs : List Visit}
    (h : Walk k a vs b) :
    b.val + 4 * (vs.filter (high k)).length = a.val + vs.length := by
  induction h with
  | nil => simp
  | @cons a b c v vs step _ ih =>
    cases hv : high k v with
    | false =>
      simp [Step, hv] at step
      simp [hv]
      omega
    | true =>
      simp [Step, hv] at step
      simp [hv]
      omega

theorem count {k : Nat} {vs : List Visit} (h : Cyclic k vs) :
    vs.length = 4 * (vs.filter (high k)).length := by
  obtain ⟨a, ha⟩ := h
  have hb := balance ha
  omega

/-- Index 0 denotes depth 1. Every step filters the preceding list in order. -/
def layer (vs : List Visit) : Nat → List Visit
  | 0 => vs
  | i + 1 => (layer vs i).filter (high (i + 1))

def Rule (vs : List Visit) (i : Nat) : Prop :=
  (layer vs i).length > 0 → Cyclic (i + 1) (layer vs i)

/-- Only the first n levels are used. -/
theorem factor {vs : List Visit} (n : Nat) (h : ∀ i, i < n → Rule vs i) :
    vs.length = 4 ^ n * (layer vs n).length := by
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have one : (layer vs n).length = 4 * (layer vs (n + 1)).length := by
      rw [layer]
      by_cases hp : (layer vs n).length > 0
      · exact count (h n (by omega) hp)
      · have he : layer vs n = [] := List.length_eq_zero_iff.mp (by omega)
        simp [he]
    rw [prev, one, Nat.pow_succ, Nat.mul_assoc]

/-- Once 4^n exceeds the number of visits, the rules are inconsistent. -/
theorem finite_obstruction {vs : List Visit} {n : Nat} (pos : 0 < vs.length)
    (small : vs.length < 4 ^ n) (h : ∀ i, i < n → Rule vs i) : False := by
  have he := factor n h
  cases hc : (layer vs n).length with
  | zero => rw [hc, Nat.mul_zero] at he; omega
  | succ t => rw [hc, Nat.mul_succ] at he; omega

theorem no_cycle {vs : List Visit} (pos : 0 < vs.length)
    (h : ∀ i, Rule vs i) : False := by
  have growth : ∀ n : Nat, n < 4 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  exact finite_obstruction pos (growth vs.length) (fun i _ => h i)

/-- A finite list forces failure at a specific nonempty layer. -/
theorem bad_layer {vs : List Visit} {n : Nat} (pos : 0 < vs.length)
    (small : vs.length < 4 ^ n) :
    ∃ i, i < n ∧ 0 < (layer vs i).length ∧ ¬ Cyclic (i+1) (layer vs i) := by
  apply Classical.byContradiction
  intro h
  apply finite_obstruction pos small
  intro i hi hp
  apply Classical.byContradiction
  exact fun hbad => h ⟨i, hi, hp, hbad⟩

/-!
A conditional induction for the exclusion argument. Fix a single proposed
orbit. Good i represents perturbation estimates at depth i+1. Links i
represents valid link data and bounds at that depth. In an application,
these predicates must have concrete definitions for this same orbit.

The hypotheses are separate obligations. In particular, the implication
called 'recover' is where the uniform first-failure estimate must be proved.
The theorem does not establish any estimate for a dynamical system.
-/
theorem exclude_of_estimates {vs : List Visit} (pos : 0 < vs.length)
    (L : Nat) (Good Links : Nat → Prop)
    (initial : Links 0)
    (base : ∀ i, i < L + 2 → Good i)
    (build : ∀ i, Links i → Good i → Rule vs i ∧ Links (i+1))
    (recover : ∀ i, L + 2 ≤ i →
      (∀ j, j < i → Good j ∧ Links j ∧ Rule vs j) → Links i → ¬ Good i → False) :
    False := by
  have allLevels : ∀ i, Good i ∧ Links i ∧ Rule vs i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have hl : Links i := by
        cases i with
        | zero => exact initial
        | succ j =>
          obtain ⟨hg, hj, _⟩ := ih j (by omega)
          exact (build j hj hg).2
      have hg : Good i := by
        by_cases he : i < L + 2
        · exact base i he
        · exact Classical.byContradiction (recover i (by omega) ih hl)
      exact ⟨hg, hl, (build i hl hg).1⟩
  exact no_cycle pos fun i => (allLevels i).2.2

#print axioms factor
#print axioms finite_obstruction
#print axioms no_cycle

#print axioms bad_layer
#print axioms exclude_of_estimates

end Carry

/-!
Exact separation of four weighted digit differences.
Everything here uses integers or rationals. This file has no dependency
on a geometric construction, a numerical tolerance or an external solver.
-/

namespace Digits

/-- Clearing a denominator. The bound on y is strictly below 3757. -/
theorem short_multiple (y z : Int) (hy : -3248 ≤ y ∧ y ≤ 3248)
    (h : y = 3757 * z) : y = 0 := by
  have hz : z = 0 := by omega
  omega

/-- A Bezout certificate forces y to be a multiple of 3757. -/
theorem split_relation (A B r s x y : Int) (hb : B ≠ 0) (hd : 3757 ∣ B)
    (hr : r*A - 3757*s = 1) (hy : -3248 ≤ y ∧ y ≤ 3248)
    (h : B*x + A*y = 0) : x = 0 ∧ y = 0 := by
  have hAy : 3757 ∣ A*y := by
    rw [← Int.neg_eq_of_add_eq_zero h]
    exact Int.dvd_neg.mpr (Int.dvd_mul_of_dvd_left hd)
  have hdiv : 3757 ∣ (r*A - 3757*s)*y := by
    rw [Int.sub_mul, Int.mul_assoc]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hAy)
      (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left (Int.dvd_refl 3757)))
  rw [hr, Int.one_mul] at hdiv
  obtain ⟨z, hz⟩ := hdiv
  have hy0 := short_multiple y z hy hz
  rw [hy0, Int.mul_zero, Int.add_zero] at h
  exact ⟨(Int.mul_eq_zero.mp h).resolve_left hb, hy0⟩

theorem small101 (q v : Int) (hv : -64 ≤ v ∧ v ≤ 64) (h : 101*q = v) :
    v = 0 := by
  have hq : q = 0 := by omega
  omega

theorem reduce101 (t b k : Int) (hb : -64 ≤ k*b ∧ k*b ≤ 64)
    (h : 101*t = (101*k + k)*b) : k*b = 0 := by
  apply small101 (t-k*b) _ hb
  rw [Int.mul_sub, h, Int.add_mul, Int.mul_assoc]
  clear h
  omega

theorem two_equations (a b c d : Int) (hb : -8 ≤ b ∧ b ≤ 8) (hc : -8 ≤ c ∧ c ≤ 8)
    (hx : 101 * (7*a+d) - 816*b = 0) (hy : 101 * (a+d) - 204*c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hb0 : 8*b = 0 := reduce101 (7*a+d) b 8 (by clear hx hy; omega) (Int.sub_eq_zero.mp hx)
  have hc0 : 2*c = 0 := reduce101 (a+d) c 2 (by clear hx hy; omega) (Int.sub_eq_zero.mp hy)
  have bz : b = 0 := (Int.mul_eq_zero.mp hb0).resolve_left (by decide)
  have cz : c = 0 := (Int.mul_eq_zero.mp hc0).resolve_left (by decide)
  rw [bz, Int.mul_zero, Int.sub_zero] at hx
  rw [cz, Int.mul_zero, Int.sub_zero] at hy
  have hx' := (Int.mul_eq_zero.mp hx).resolve_left (by decide)
  have hy' := (Int.mul_eq_zero.mp hy).resolve_left (by decide)
  clear hx hy
  omega

def kap (v : Rat) : Rat :=
  let u := v - 13/32
  1 / (u * ((1 + u*u) * (1 + u*u)))

def R : Rat :=
  (7 * kap 0 - 8 * kap (1/8) + kap 1) / (-kap 0 + 2 * kap (1/2) - kap 1)

def w0 : Rat := 7 + R
def w1 : Rat := -8
def w2 : Rat := -2 * R
def w3 : Rat := 1 + R

theorem ratio : R = 71679958608108949 / 123815359652007972 := by decide +kernel

theorem annihilates :
    w0 + w1 + w2 + w3 = 0 ∧
    w1 * (1/8) + w2 * (1/2) + w3 = 0 ∧
    w0 * kap 0 + w1 * kap (1/8) + w2 * kap (1/2) + w3 * kap 1 = 0 ∧
    w0 ≠ 0 ∧ w1 ≠ 0 ∧ w2 ≠ 0 ∧ w3 ≠ 0 ∧
    -kap 0 + 2 * kap (1/2) - kap 1 > 0 := by decide +kernel

theorem expand (r a b c d : Rat) :
    101 * ((7+r)*a + (-8)*(102/101)*b + (-2*r)*(102/101)*c + (1+r)*d) =
      (101*(7*a+d)-816*b) + r*(101*(a+d)-204*c) := by
  grind

theorem clear_rat (x y : Int)
    (h : (x : Rat) + R * (y : Rat) = 0) :
    123815359652007972*x + 71679958608108949*y = 0 := by
  have ht := congrArg (fun t : Rat => 123815359652007972 * t) h
  have hc : 123815359652007972 * R = 71679958608108949 := by decide +kernel
  change 123815359652007972 * ((x : Rat) + R * y) = 123815359652007972 * (0 : Rat) at ht
  rw [Rat.mul_add, ← Rat.mul_assoc _ R _, hc, Rat.mul_zero] at ht
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul,
      Rat.intCast_ofNat, Rat.intCast_ofNat, Rat.intCast_zero]
  exact ht

/-- The row test, valid for the full integer box, including all scaled differences. -/
theorem separate (a b c d : Int)
    (ha : -8 ≤ a ∧ a ≤ 8) (hb : -8 ≤ b ∧ b ≤ 8)
    (hc : -8 ≤ c ∧ c ≤ 8) (hd : -8 ≤ d ∧ d ≤ 8)
    (h : w0*a + w1*(102/101)*b + w2*(102/101)*c + w3*d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have bound : -3248 ≤ 101*(a+d)-204*c ∧ 101*(a+d)-204*c ≤ 3248 := by omega
  have hr : ((101*(7*a+d)-816*b : Int) : Rat) +
      R * ((101*(a+d)-204*c : Int) : Rat) = 0 := by
    simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_ofNat]
    rw [← expand]
    unfold w0 w1 w2 w3 at h
    rw [h, Rat.mul_zero]
  have he := clear_rat _ _ hr
  have hB : (3757 : Int) ∣ 123815359652007972 :=
    ⟨32955911538996, by decide +kernel⟩
  have hz := split_relation 71679958608108949 123815359652007972
    1562 29801462695199941 _ _ (by decide +kernel) hB (by decide +kernel) bound he
  exact two_equations a b c d hb hc hz.1 hz.2

/-- All four digits lie on this larger grid of nine equally spaced points. -/
def GridDiff (x : Rat) : Prop :=
  ∃ a : Int, (-8 ≤ a ∧ a ≤ 8) ∧ x = (a : Rat)/8

theorem grid_difference (i j : Fin 9) :
    GridDiff (((i.val : Int) : Rat)/8 - ((j.val : Int) : Rat)/8) := by
  refine ⟨(i.val : Int) - j.val, by omega, ?_⟩
  rw [Rat.intCast_sub]
  grind

theorem weighted_separation {a b c d : Rat}
    (ha : GridDiff a) (hb : GridDiff b) (hc : GridDiff c) (hd : GridDiff d)
    (h : w0*a + w1*(102/101)*b + w2*(102/101)*c + w3*d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  obtain ⟨k, hk, rfl⟩ := hc
  obtain ⟨l, hl, rfl⟩ := hd
  have h8 : w0*i + w1*(102/101)*j + w2*(102/101)*k + w3*l = 0 := by grind
  obtain ⟨rfl, rfl, rfl, rfl⟩ := separate i j k l hi hj hk hl h8
  decide +kernel

#print axioms ratio
#print axioms annihilates
#print axioms grid_difference
#print axioms weighted_separation

end Digits
