module

public import ClosingVerification.UnfoldChain
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Four consecutive subblocks with short comparisons between adjacent
endpoints give a subexponential comparison between arbitrary marks. -/

noncomputable section
namespace Closing.Fold.Exponent
open Unfold
set_option maxHeartbeats 800000

def marks (s : ℕ) : ℕ → Finset ℕ
  | 0 => {s}
  | k+1 => (Finset.range 4).biUnion fun j => marks (s+j*returnTime k) k

variable {s k i j d e : ℕ}

theorem mem_marks_succ : i ∈ marks s (k+1) ↔
    ∃ d < 4, i ∈ marks (s + d * returnTime k) k := by
  simp only [marks, Finset.mem_biUnion, Finset.mem_range]

theorem left_mem_marks (s k : ℕ) : s ∈ marks s k := by
  induction k generalizing s with
  | zero => simp [marks]
  | succ k ih =>
    exact mem_marks_succ.mpr ⟨0, by decide, by simpa using ih s⟩

private theorem right_eq (s k : ℕ) :
    s + span (k+1) = s + 3 * returnTime k + span k := by
  rw [span,returnTime]
  omega

theorem right_mem_marks (s k : ℕ) : s + span k ∈ marks s k := by
  induction k generalizing s with
  | zero => simp [marks,span]
  | succ k ih =>
    rw [right_eq]
    exact mem_marks_succ.mpr ⟨3,by decide,ih _⟩

theorem marks_bounds (h : i ∈ marks s k) : s ≤ i ∧ i ≤ s + span k := by
  induction k generalizing s with
  | zero => simp [marks] at h; subst i; omega
  | succ k ih =>
    obtain ⟨d,hd,hi⟩ := mem_marks_succ.mp h
    have := ih hi
    have := Nat.mul_le_mul_right (returnTime k) (show d ≤ 3 by omega)
    rw [right_eq]
    omega

private theorem separated (s k : ℕ) (hd : d < e) :
    s + d * returnTime k + span k < s + e * returnTime k := by
  have h := Nat.mul_le_mul_right (returnTime k) (show d+1 ≤ e from hd)
  rw [Nat.succ_mul] at h
  have ht : span k < returnTime k := by unfold returnTime gap; omega
  omega

private theorem child_order (hi : i ∈ marks (s + d * returnTime k) k)
    (hj : j ∈ marks (s + e * returnTime k) k) (hij : i ≤ j) : d ≤ e := by
  by_contra! h
  exact (separated s k h).not_ge
    ((marks_bounds hi).1.trans (hij.trans (marks_bounds hj).2))

theorem card_marks (s k : ℕ) : (marks s k).card = 4^k := by
  induction k generalizing s with
  | zero => simp [marks]
  | succ k ih =>
    have hd : (↑(Finset.range 4) : Set ℕ).PairwiseDisjoint
        (fun d => marks (s+d*returnTime k) k) := by
      intro a _ b _ h
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact h (le_antisymm (child_order hx hy le_rfl) (child_order hy hx le_rfl))
    rw [marks,Finset.card_biUnion hd]
    simp [ih, pow_succ, Nat.mul_comm]

theorem consecutive_marks (hi : i ∈ marks s k) (hj : j ∈ marks s k)
    (hij : i < j) (h : ∀ n ∈ marks s k, i < n → n < j → False) :
    ∃ d < k, j = i + gap d := by
  induction k generalizing s with
  | zero =>
    simp only [marks, Finset.mem_singleton] at hi hj
    omega
  | succ k ih =>
    obtain ⟨d,hd,hi'⟩ := mem_marks_succ.mp hi
    obtain ⟨e,he,hj'⟩ := mem_marks_succ.mp hj
    rcases (child_order hi' hj' hij.le).eq_or_lt with rfl|hlt
    · obtain ⟨u,hu,hue⟩ := ih hi' hj' (fun n hn =>
        h n (mem_marks_succ.mpr ⟨_,hd,hn⟩))
      exact ⟨u,by omega,hue⟩
    have h1 := (marks_bounds hi').2
    have h2 := (marks_bounds hj').1
    have h3 := separated s k hlt
    have h4 : i = s+d*returnTime k+span k := h1.eq_or_lt.resolve_right fun hl =>
      h _ (mem_marks_succ.mpr ⟨d,hd,right_mem_marks _ _⟩) hl (h3.trans_le h2)
    have h5 : s + (d+1) * returnTime k ≤ j :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlt) s).trans h2
    have h6 : s + (d+1) * returnTime k = j := h5.eq_or_lt.resolve_right fun hl =>
      h _ (mem_marks_succ.mpr ⟨d+1,by omega,left_mem_marks _ _⟩)
        (h1.trans_lt (separated s k (Nat.lt_succ_self d))) hl
    refine ⟨k,Nat.lt_succ_self k,?_⟩
    rw [← h6,h4,Nat.succ_mul,returnTime]
    omega

def Within (C x y : ℝ) : Prop := x ≤ C*y ∧ y ≤ C*x

def Full (C : ℝ) (w : ℕ → ℝ) (s : ℕ) : ℕ → Prop
  | 0 => True
  | k+1 =>
    Within C (w s) (w (s + span (k+1))) ∧
    (∀ d < 4, Full C w (s+d*returnTime k) k) ∧
    (∀ d < 3, Within C (w (s+d*returnTime k+span k)) (w (s+(d+1)*returnTime k)))

variable {C α : ℝ} {w : ℕ → ℝ}

namespace Within
variable {x y z A B : ℝ}

theorem symm (h : Within A x y) : Within A y x := ⟨h.2,h.1⟩

theorem trans (h : Within A x y) (g : Within B y z) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Within (A*B) x z := by
  constructor
  · rw [mul_assoc]
    exact h.1.trans (mul_le_mul_of_nonneg_left g.1 ha)
  · rw [mul_comm A B,mul_assoc]
    exact g.2.trans (mul_le_mul_of_nonneg_left h.2 hb)

theorem mono (h : Within A x y) (hx : 0 ≤ x) (hy : 0 ≤ y) (hab : A ≤ B) :
    Within B x y :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hab hy),
   h.2.trans (mul_le_mul_of_nonneg_right hab hx)⟩

theorem self (ha : 1 ≤ A) (hx : 0 ≤ x) : Within A x x :=
  ⟨le_mul_of_one_le_left hx ha,le_mul_of_one_le_left hx ha⟩

end Within

theorem Full.ends (h : Full C w s k) (hC : 1 ≤ C) (hw : ∀ n, 0 ≤ w n) :
    Within C (w s) (w (s+span k)) := by
  cases k with
  | zero => exact Within.self hC (hw _)
  | succ k => rw [Full] at h; exact h.1


private theorem entry (h : Full C w s (k+1)) (hC : 1 ≤ C)
    (hw : ∀ n, 0 ≤ w n) (hd : d < 4) :
    Within (C^6) (w s) (w (s+d*returnTime k)) := by
  have h0 : 0 ≤ C := zero_le_one.trans hC
  have he : Within (C^(2*d)) (w s) (w (s+d*returnTime k)) := by
    rw [Full] at h
    induction d with
    | zero => simpa using Within.self (le_refl (1 : ℝ)) (hw s)
    | succ d ih =>
      have hd' : d < 4 := by omega
      have g := (ih hd').trans ((h.2.1 d hd').ends hC hw) (by positivity) h0
      have b := g.trans (h.2.2 d (by omega)) (by positivity) h0
      rw [show 2*(d+1) = 2*d + 1 + 1 by omega,pow_succ,pow_succ]
      exact b
  exact he.mono (hw _) (hw _) (pow_le_pow_right₀ hC (by omega))

private theorem child_end (h : Full C w s (k+1)) (hC : 1 ≤ C)
    (hw : ∀ n, 0 ≤ w n) (hd : d < 4) :
    Within (C^7) (w s) (w (s+d*returnTime k+span k)) := by
  have h0 : 0 ≤ C := zero_le_one.trans hC
  have e := entry h hC hw hd
  rw [Full] at h
  rw [show (7 : ℕ) = 6+1 from rfl,pow_succ]
  exact e.trans ((h.2.1 d hd).ends hC hw) (by positivity) h0

private theorem extend_side {x y z : ℝ} {n m N : ℕ}
    (hC : 1 ≤ C) (ha : 1 < α) (hN : C^8 ≤ α^N)
    (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h : Within ((C^8)^(min k N) * α^n) x y)
    (g : Within (C^8) y z) (hg : y = z ∨ k ≤ m) :
    Within ((C^8)^(min (k+1) N) * α^(n+m)) x z := by
  have h0 : 0 ≤ C := zero_le_one.trans hC
  have ha0 : 0 < α := zero_lt_one.trans ha
  have h8 : 1 ≤ C^8 := one_le_pow₀ hC
  rcases hg with rfl|hm
  · exact h.mono hx hz (mul_le_mul (pow_le_pow_right₀ h8 (by omega))
      (pow_le_pow_right₀ ha.le (by omega)) (by positivity) (by positivity))
  apply (h.trans g (by positivity) (by positivity)).mono hx hz
  rw [pow_add]
  by_cases hk : k < N
  · rw [min_eq_left hk.le, min_eq_left (show k+1 ≤ N from hk),pow_succ]
    calc
      _ = (C^8)^k * C^8 * (α^n * 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (one_le_pow₀ ha.le) (by positivity)) (by positivity)
  · rw [min_eq_right (by omega : N ≤ k),min_eq_right (by omega : N ≤ k+1),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hN.trans (pow_le_pow_right₀ ha.le (by omega))) (by positivity))
        (by positivity)

private theorem sides {N : ℕ} (hC : 1 ≤ C) (ha : 1 < α) (hN : C^8 ≤ α^N)
    (hw : ∀ n, 0 ≤ w n) (h : Full C w s k) (hi : i ∈ marks s k) :
    Within ((C^8)^(min k N) * α^(i-s)) (w i) (w s) ∧
    Within ((C^8)^(min k N) * α^(s+span k-i)) (w i) (w (s+span k)) := by
  have h0 : 0 ≤ C := zero_le_one.trans hC
  induction k generalizing s with
  | zero =>
    simp only [marks, Finset.mem_singleton] at hi
    subst i
    simp [Within,span]
  | succ k ih =>
    obtain ⟨d,hd,hi'⟩ := mem_marks_succ.mp hi
    have e := entry h hC hw hd
    have u := child_end h hC hw hd
    rw [Full] at h
    obtain ⟨l,r⟩ := ih (h.2.1 d hd) hi'
    obtain ⟨hl,hr⟩ := marks_bounds hi'
    have ht : k ≤ returnTime k := by unfold returnTime gap; omega
    constructor
    · have g : Within (C^8) (w (s+d*returnTime k)) (w s) :=
        e.symm.mono (hw _) (hw _) (pow_le_pow_right₀ hC (by decide))
      rw [← Nat.sub_add_sub_cancel hl (Nat.le_add_right s (d*returnTime k))]
      apply extend_side hC ha hN (hw _) (hw _) l g
      by_cases hd' : d = 0
      · left; simp [hd']
      right
      have h1 := Nat.mul_le_mul_right (returnTime k) (by omega : 1 ≤ d)
      omega
    · have g : Within (C^8) (w (s+d*returnTime k+span k)) (w (s+span (k+1))) := by
        rw [show (8 : ℕ) = 7+1 from rfl,pow_succ]
        exact u.symm.trans h.1 (by positivity) h0
      have h3 := Nat.mul_le_mul_right (returnTime k) (show d ≤ 3 by omega)
      have hg : s+d*returnTime k+span k ≤ s+span (k+1) := by rw [right_eq]; omega
      rw [← Nat.sub_add_sub_cancel hg hr, Nat.add_comm (s+span (k+1)-(s+d*returnTime k+span k))]
      apply extend_side hC ha hN (hw _) (hw _) r g
      rw [right_eq]
      by_cases hd' : d = 3
      · left; rw [hd']
      right
      have h2 := Nat.mul_le_mul_right (returnTime k) (by omega : d ≤ 2)
      omega


/-- The growth envelope between two marks is independent of the total
depth and of the positions of the two marks in the large block. -/
theorem subexponential (hC : 1 ≤ C) (ha : 1 < α) :
    ∃ B : ℝ, 0 < B ∧ ∀ {w : ℕ → ℝ} {s k i j : ℕ}, (∀ n, 0 ≤ w n) →
      Full C w s k → i ∈ marks s k → j ∈ marks s k → i ≤ j →
      Within (B * α^(j-i)) (w i) (w j) := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (C^8) ha
  have h0 : 0 < C := zero_lt_one.trans_le hC
  have ha0 : 0 < α := zero_lt_one.trans ha
  have h8 : 1 ≤ C^8 := one_le_pow₀ hC
  let B := (C^8)^N * C^13 * (C^8)^N
  have hB : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h8) (one_le_pow₀ hC)) (one_le_pow₀ h8)
  refine ⟨B,zero_lt_one.trans_le hB,?_⟩
  intro w s k i j hw hf hi hj hij
  induction k generalizing s with
  | zero =>
    simp only [marks, Finset.mem_singleton] at hi hj
    rw [hi,hj,Nat.sub_self,pow_zero,mul_one]
    exact Within.self hB (hw _)
  | succ k ih =>
    obtain ⟨d,hd,hi'⟩ := mem_marks_succ.mp hi
    obtain ⟨e,he,hj'⟩ := mem_marks_succ.mp hj
    have hch : ∀ d < 4, Full C w (s+d*returnTime k) k := by
      rw [Full] at hf
      exact hf.2.1
    rcases (child_order hi' hj' hij).eq_or_lt with rfl|hlt
    · exact ih (hch _ hd) hi' hj'
    have l := (sides hC ha hN.le hw (hch _ hd) hi').2
    have r := (sides hC ha hN.le hw (hch _ he) hj').1.symm
    have g := (child_end hf hC hw hd).symm.trans (entry hf hC hw he)
      (by positivity) (by positivity)
    rw [← pow_add] at g
    have h := (l.trans g (by positivity) (by positivity)).trans r
      (by positivity) (by positivity)
    apply h.mono (hw _) (hw _)
    let p := s + d * returnTime k + span k - i
    let q := j - (s + e * returnTime k)
    have hpq : p + q ≤ j-i := by
      have hi'' := (marks_bounds hi').2
      have hj'' := (marks_bounds hj').1
      have he' := separated s k hlt
      unfold p q
      omega
    have ht := pow_le_pow_right₀ h8 (Nat.min_le_right k N)
    change (C^8)^(min k N) * α^p * C^13 * ((C^8)^(min k N) * α^q) ≤ _
    calc
      _ = ((C^8)^(min k N) * C^13 * (C^8)^(min k N)) * α^(p + q) := by
         rw [pow_add]
         ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right ht (by positivity)) ht (by positivity) (by positivity))
        (pow_le_pow_right₀ ha.le hpq) (by positivity) (zero_le_one.trans hB)

#print axioms card_marks
#print axioms consecutive_marks
#print axioms subexponential
end Closing.Fold.Exponent

