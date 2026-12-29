module

public import ClosingVerification.METGrowth

@[expose] public section
/-! For an upper triangular adapted frame, solve the coefficient equations
from the last row upwards. Dividing by the actual norm handles cancellation
between columns of equal exponent without any separation hypothesis. -/
noncomputable section
open Filter Topology Finset
namespace Closing.MET
set_option maxHeartbeats 1200000
variable {d : ℕ}

structure Tri (Q : ℤ → Fin d → Fin d → ℝ) (l : Fin d → ℝ) : Prop where
  upper : ∀ n i j, j < i → Q n i j = 0
  pos : ∀ n i, 0 < Q n i i
  bound : ∀ i j, growth (fun n => Q n i j) (l j)
  diag : ∀ i, growth (fun n => (Q n i i)⁻¹) (-l i)

variable {Q : ℤ → Fin d → Fin d → ℝ} {l c : Fin d → ℝ} {C : ℝ} {w : ℤ → ℝ}

theorem Tri.reverse (h : Tri Q l) : Tri (fun n => Q (-n)) (fun i => -l i) :=
  ⟨fun n => h.upper (-n), fun n => h.pos (-n),fun i j => growth_reverse (h.bound i j),
    fun i => growth_reverse (h.diag i)⟩

def row (Q : ℤ → Fin d → Fin d → ℝ) (c : Fin d → ℝ) (i : Fin d) (n : ℤ) :=
  ∑ j, c j * Q n i j

private theorem point_pos (h : Tri Q l) (hc : ∃ i, c i ≠ 0) (hC : 0 < C)
    (hl : ∀ n i, |row Q c i n| ≤ C * w n) (n : ℤ) : 0 < w n := by
  obtain ⟨j,hj⟩ := hc
  let s := univ.filter fun i => c i ≠ 0
  have hs : s.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let i := s.max' hs
  have hi := (mem_filter.mp (max'_mem s hs)).2
  have he : row Q c i n = c i * Q n i i := by
    unfold row
    apply sum_eq_single_of_mem i (mem_univ _)
    intro k _ hk
    by_cases h0 : c k = 0
    · rw [h0,zero_mul]
    have hle : k ≤ i := le_max' s _ (mem_filter.mpr ⟨mem_univ _,h0⟩)
    rw [h.upper _ _ _ (lt_of_le_of_ne hle hk),mul_zero]
  have ho := hl n i
  rw [he] at ho
  exact pos_of_mul_pos_right ((abs_pos.mpr (mul_ne_zero hi (h.pos n i).ne')).trans_le ho) hC.le

private theorem coefficient (h : Tri Q l) (hw : ∀ n, 0 < w n)
    (hl : ∀ n i, |row Q c i n| ≤ C * w n) (i : Fin d) :
    growth (fun n => (c i * Q n i i) / w n) 0 := by
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have hr : growth (fun n => row Q c i n / w n) 0 := by
      refine growth_bdd ⟨C, fun n => ?_⟩
      rw [abs_div,abs_of_pos (hw n)]
      exact (div_le_iff₀ (hw n)).mpr (hl n i)
    have ht : growth (fun n => ∑ j ∈ univ.erase i, (c j * Q n i j) / w n) 0 := by
      apply growth_sum _ (f := fun j n => (c j * Q n i j) / w n)
      intro j hj
      rcases (mem_erase.mp hj).1.lt_or_gt with hj' | hj'
      · simpa only [h.upper _ _ _ hj',mul_zero,zero_div] using growth_zero 0
      have h' := (ih j hj').mul ((h.bound i j).mul (h.diag j))
      rw [add_neg_cancel,add_zero] at h'
      refine h'.dom (fun n => le_of_eq ?_)
      have hne := (h.pos n j).ne'
      congr 1
      field_simp
    have h' := growth_sub hr ht
    have he (n : ℤ) :
        row Q c i n / w n - ∑ j ∈ univ.erase i, (c j * Q n i j) / w n =
          c i * Q n i i / w n := by
      rw [← sum_div, ← sub_div, row, ← add_sum_erase _ _ (mem_univ i),add_sub_cancel_right]
    simpa only [he] using h'

private theorem inverse_bound (h : Tri Q l) (hw : ∀ n, 0 < w n)
    (hl : ∀ n i, |row Q c i n| ≤ C * w n) {i : Fin d} (hi : c i ≠ 0) :
    growth (fun n => (w n)⁻¹) (-l i) := by
  have h' := ((coefficient h hw hl i).mul (h.diag i)).mul (growth_const (c i)⁻¹)
  rw [zero_add,add_zero] at h'
  refine h'.dom (fun n => le_of_eq ?_)
  have hne := (h.pos n i).ne'
  congr 1
  field_simp

private theorem row_bound (h : Tri Q l) {j : Fin d}
    (hj : ∀ k, c k ≠ 0 → l k ≤ l j) (i : Fin d) :
    growth (fun n => if 0 ≤ n then row Q c i n else 0) (l j) := by
  have hb : growth (fun n => ∑ k, if 0 ≤ n then c k * Q n i k else 0) (l j) := by
    apply growth_sum _ (f := fun k n => if 0 ≤ n then c k * Q n i k else 0)
    intro k _
    by_cases hk : c k = 0
    · simpa only [hk,zero_mul,ite_self] using growth_zero (l j)
    have hh := (growth_const (c k)).mul (h.bound i k)
    rw [zero_add] at hh
    exact growth_cut hh (hj k hk)
  refine hb.dom (fun n => ?_)
  by_cases hn : 0 ≤ n <;> simp [hn,row]

theorem max_rate (h : Tri Q l) (hc : ∃ i, c i ≠ 0) (hC : 0 < C)
    (hl : ∀ n i, |row Q c i n| ≤ C * w n)
    (hu : ∀ n, w n ≤ C * ∑ i, |row Q c i n|) :
    (∀ n : ℕ, 0 < w n) ∧ ∃ i, c i ≠ 0 ∧ (∀ j, c j ≠ 0 → l j ≤ l i) ∧
      Tendsto (fun n : ℕ => Real.log (w n) / n) atTop (𝓝 (l i)) := by
  have hw := point_pos h hc hC hl
  obtain ⟨k,hk⟩ := hc
  let s := univ.filter fun i => c i ≠ 0
  obtain ⟨i,hi,hm⟩ := exists_max_image s l ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  have hi' : c i ≠ 0 := (mem_filter.mp hi).2
  have hm' (j) (hj : c j ≠ 0) := hm j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  refine ⟨fun n => hw n,i,hi',hm',?_⟩
  let u (n : ℤ) := if 0 ≤ n then w n else 0
  have he (n : ℕ) : u n = w n := ite_eq_left (Int.natCast_nonneg _)
  have hg : growth u (l i) := by
    have hs := growth_sum univ (f := fun j n => |if 0 ≤ n then row Q c j n else 0|)
      (fun j _ => growth_abs (row_bound h hm' j))
    have hb := (growth_const C).mul hs
    rw [zero_add] at hb
    refine hb.dom (fun n => ?_)
    by_cases hn : 0 ≤ n
    · simp only [u,ite_eq_left hn,abs_of_pos (hw n)]
      exact (hu n).trans (le_abs_self _)
    · simp [u,hn]
  have hr : growth (fun n => (u n)⁻¹) (-l i) := by
    apply (inverse_bound h hw hl hi').dom
    intro n
    by_cases hn : 0 ≤ n <;> simp [u,hn]
  simpa only [he] using growth_limit hg hr (fun n => (he n).symm ▸ hw n)

end Closing.MET
