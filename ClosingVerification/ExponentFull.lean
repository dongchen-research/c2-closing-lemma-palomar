module

public import ClosingVerification.ExponentBlocks
public import ClosingVerification.ExponentCones

@[expose] public section
/-! Pass the scalar and cone controls down the complete four-child tree. -/
noncomputable section
namespace Closing.Fold.Exponent
open Unfold
set_option maxHeartbeats 1500000

def Block (r t : ℝ) (k : ℕ) (x y : Ends) : Prop :=
  ‖x‖ = ‖x.1‖ → ‖y‖ = ‖y.1‖ →
  r^k * ‖x.2.1‖ ≤ t^k * ‖x‖ → r^k * ‖y.2.2‖ ≤ t^k * ‖y‖ →
  Within 8 ‖x‖ ‖y‖

def TreeTest (r t : ℝ) (w : ℕ → Ends) (s : ℕ) : ℕ → Prop
  | 0 => True
  | n+1 => Block r t (n+1) (w s) (w (s+span (n+1))) ∧
    (∀ j < 4, TreeTest r t w (s+j*returnTime n) n) ∧
    (∀ j < 3, Control r t n (w (s+j*returnTime n+span n)) (w (s+(j+1)*returnTime n)))

variable {r t : ℝ} {w : ℕ → Ends} {s k i j : ℕ}

private theorem sep (s k : ℕ) {d e : ℕ} (h : d < e) :
    s + d * returnTime k + span k < s + e * returnTime k := by
  have h1 := Nat.mul_le_mul_right (returnTime k) (show d+1 ≤ e from h)
  rw [Nat.succ_mul] at h1
  have ht : span k < returnTime k := by unfold returnTime gap; omega
  omega

theorem TreeTest.growth (h : TreeTest r t w s k)
    (hi : i ∈ marks s k) (hj : j ∈ marks s k) (hij : i ≤ j) :
    Growth (j-i) (w i) (w j) := by
  induction k generalizing i j s with
  | zero =>
    simp only [marks,Finset.mem_singleton] at hi hj
    rw [hi,hj,Nat.sub_self]
    exact Growth.zero _
  | succ k ih =>
    rw [TreeTest] at h
    obtain ⟨d,hd,hi'⟩ := mem_marks_succ.mp hi
    obtain ⟨e,he,hj'⟩ := mem_marks_succ.mp hj
    have hd' := (marks_bounds hi').1
    have hd'' := (marks_bounds hi').2
    have hde : d ≤ e := by
      by_contra! hlt
      exact (sep s k hlt).not_ge (hd'.trans (hij.trans (marks_bounds hj').2))
    have aux (a : ℕ) (ha : d ≤ a) (ha' : a < 4) (v : ℕ)
        (hv : v ∈ marks (s+a*returnTime k) k) (hiv : i ≤ v) :
        Growth (v-i) (w i) (w v) := by
      induction a, ha using Nat.le_induction generalizing v with
      | base => exact ih (h.2.1 d hd) hi' hv hiv
      | succ a ha ia =>
        have h₀ : i ≤ s+a*returnTime k+span k := by
          have := Nat.mul_le_mul_right (returnTime k) ha
          omega
        have h₁ := ia (by omega) _ (right_mem_marks _ _) h₀
        have h₂ := (h.2.2 a (by omega)).1
        have h₃ := ih (h.2.1 (a+1) ha') (left_mem_marks _ _) hv (marks_bounds hv).1
        have heq : v-i = s+a*returnTime k+span k-i + gap k +
            (v-(s+(a+1)*returnTime k)) := by
          have hbound := (marks_bounds hv).1
          have hstep : s+(a+1)*returnTime k = s+a*returnTime k+span k+gap k := by
            rw [Nat.succ_mul,returnTime]
            omega
          omega
        rw [heq]
        exact (h₁.trans h₂).trans h₃
    exact aux e hde he j hj' hij

theorem TreeTest.scalar (h : TreeTest r t w s k)
    (hl : (w s).2.1 = 0) (hu : (w (s+span k)).2.2 = 0)
    (hi : i ∈ marks s k) : ‖w i‖ = ‖(w i).1‖ := by
  have hp : Plus (w i) → ‖w i‖ = 0 := by
    intro hx
    obtain ⟨h₁,h₂⟩ := (h.growth hi (right_mem_marks _ _) (marks_bounds hi).2).1 hx
    unfold Plus at h₁
    rw [hu,norm_zero] at h₁
    exact le_antisymm ((le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀
      (show (1:ℝ) ≤ 2 by norm_num))).trans (h₂.trans h₁)) (norm_nonneg _)
  have hm : Minus (w i) → ‖w i‖ = 0 := by
    intro hx
    obtain ⟨h₁,h₂⟩ := (h.growth (left_mem_marks _ _) hi (marks_bounds hi).1).2 hx
    unfold Minus at h₁
    rw [hl,norm_zero] at h₁
    exact le_antisymm ((le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀
      (show (1:ℝ) ≤ 2 by norm_num))).trans (h₂.trans h₁)) (norm_nonneg _)
  have hv : ‖w i‖ = max ‖(w i).1‖ (max ‖(w i).2.1‖ ‖(w i).2.2‖) := by
    rw [Prod.norm_def,Prod.norm_def]
  apply le_antisymm _ (by rw [hv]; exact le_max_left _ _)
  rcases le_max_iff.mp hv.le with h₀|h₀
  · exact h₀
  rcases le_max_iff.mp h₀ with h₁|h₁
  · exact (hm h₁).le.trans (norm_nonneg _)
  · exact (hp h₁).le.trans (norm_nonneg _)

private theorem down_scale (ht : 0 < t) (hr : t ≤ r) {a b : ℝ}
    (ha : 0 ≤ a) (h : r^(k+1)*a ≤ t^(k+1)*b) : r^k*a ≤ t^k*b := by
  rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at h
  have h₀ : 0 < r := ht.trans_le hr
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hr
    (mul_nonneg (pow_pos h₀ k).le ha)).trans h) ht

private theorem full_aux (h : TreeTest r t w s k) (ht : 0 < t) (hr : t ≤ r)
    (hw : ∀ i ∈ marks s k, ‖w i‖ = ‖(w i).1‖)
    (hl : r^k * ‖(w s).2.1‖ ≤ t^k * ‖w s‖)
    (hu : r^k * ‖(w (s+span k)).2.2‖ ≤ t^k * ‖w (s+span k)‖) :
    Full 8 (fun i => ‖w i‖) s k := by
  induction k generalizing s with
  | zero => simp [Full]
  | succ k ih =>
    rw [TreeTest] at h
    rw [Full]
    have edge (a : ℕ) (ha : a < 3) :=
      (h.2.2 a ha).2
        (hw _ (mem_marks_succ.mpr ⟨a,by omega,right_mem_marks _ _⟩))
        (hw _ (mem_marks_succ.mpr ⟨a+1,by omega,left_mem_marks _ _⟩))
    refine ⟨h.1 (hw _ (left_mem_marks _ _)) (hw _ (right_mem_marks _ _)) hl hu,?_,
      fun a ha => ⟨(edge a ha).1,(edge a ha).2.1⟩⟩
    intro a ha
    apply ih (h.2.1 a ha) (fun i hi => hw _ (mem_marks_succ.mpr ⟨a,ha,hi⟩))
    · cases a with
      | zero => simpa using down_scale ht hr (norm_nonneg _) hl
      | succ a => exact (edge a (by omega)).2.2.2
    · rcases (show a ≤ 3 by omega).eq_or_lt with rfl|ha'
      · have he : s + span (k+1) = s + 3 * returnTime k + span k := by
          rw [span,returnTime]
          omega
        rw [he] at hu
        exact down_scale ht hr (norm_nonneg _) hu
      · exact (edge a ha').2.2.1

theorem TreeTest.full (h : TreeTest r t w s k) (ht : 0 < t) (hr : t ≤ r)
    (hl : (w s).2.1 = 0) (hu : (w (s+span k)).2.2 = 0) :
    Full 8 (fun i => ‖w i‖) s k := by
  apply full_aux h ht hr (fun _ hi => h.scalar hl hu hi)
  · rw [hl,norm_zero,mul_zero]
    positivity
  · rw [hu,norm_zero,mul_zero]
    positivity

#print axioms TreeTest.growth
#print axioms TreeTest.full
end Closing.Fold.Exponent

