module

public import ClosingVerification.METScalar
public import ClosingVerification.METGrowth

@[expose] public section
/-! Construct an adapted upper triangular matrix of solutions for all
integer times. In column j the diagonal entry has exponent l j. Solve
the scalar equation in each preceding row, in decreasing order. -/
noncomputable section
namespace Closing.MET
set_option maxHeartbeats 1200000

variable {d : ℕ}

private theorem one_column (R : ℤ → Fin d → Fin d → ℝ) (l : Fin d → ℝ)
    (D : Fin d → ℤ → ℝ) (hR : ∀ n i j, j < i → R n i j = 0)
    (hb : ∀ i j, ∃ C, ∀ n, |R n i j| ≤ C)
    (hd : ∀ i, (∀ n, 0 < D i n) ∧ (∀ n, D i (n+1) = R n i i * D i n) ∧
      growth (D i) (l i) ∧ growth (fun n => (D i n)⁻¹) (-l i)) (j : Fin d) :
    ∃ y : Fin d → ℤ → ℝ, (∀ n i, j < i → y i n = 0) ∧ (∀ n, y j n = D j n) ∧
      (∀ i, growth (y i) (l j)) ∧ (∀ n i, y i (n+1) = ∑ k, R n i k * y k n) := by
  let Row (i : Fin d) := {x : ℤ → ℝ //
    growth x (l j) ∧ (j < i → ∀ n, x n = 0) ∧ (i = j → x = D j)}
  let part (i : Fin d) (v : ∀ k : Fin d, i < k → Row k) (k : Fin d) (n : ℤ) : ℝ :=
    if h : i < k then R n i k * (v k h).val n else 0
  let force (i : Fin d) (v : ∀ k : Fin d, i < k → Row k) (n : ℤ) : ℝ :=
    ∑ k ∈ Finset.univ.erase i, part i v k n
  have step (i : Fin d) (v : ∀ k : Fin d, i < k → Row k) :
      ∃ x : Row i, ∀ n, x.val (n+1) = R n i i * x.val n + force i v n := by
    by_cases hij : i < j
    · have hg : growth (force i v) (l j) := by
        apply growth_sum _ (f := part i v)
        intro k _
        by_cases h : i < k
        · have h1 : growth (fun n => R n i k) 0 := growth_bdd (hb i k)
          simpa only [part,dite_eq_left h,zero_add] using h1.mul (v k h).property.1
        · simpa only [part,dite_eq_right h] using growth_zero (l j)
      obtain ⟨hp,he,hf,hr⟩ := hd i
      obtain ⟨x,hx,hx'⟩ := scalar (a := fun n => R n i i) hp he hf hr hg
      exact ⟨⟨x,hx',fun h => (hij.not_ge h.le).elim,fun h => (hij.ne h).elim⟩,hx⟩
    · have hv (n : ℤ) : force i v n = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        unfold part
        split_ifs with h
        · rw [(v k h).property.2.1 (lt_of_le_of_lt (le_of_not_gt hij) h), mul_zero]
        · rfl
      rcases (le_of_not_gt hij).eq_or_lt with h|h
      · subst i
        refine ⟨⟨D j,(hd j).2.2.1,fun h => (lt_irrefl _ h).elim,fun _ => rfl⟩,fun n => ?_⟩
        rw [hv,add_zero]
        exact (hd j).2.1 n
      · refine ⟨⟨fun _ => 0,growth_zero _,fun _ _ => rfl,fun he => (h.ne he.symm).elim⟩,
          fun n => ?_⟩
        simp [hv]
  let F (i : Fin d) (v : ∀ k : Fin d, i < k → Row k) : Row i := (step i v).choose
  let V : ∀ i, Row i := wellFounded_gt.fix (C := Row) F
  refine ⟨fun i => (V i).val,fun n i hi => (V i).property.2.1 hi n,
    fun n => congrFun ((V j).property.2.2 rfl) n,fun i => (V i).property.1,fun n i => ?_⟩
  let prev : ∀ k : Fin d, i < k → Row k := fun k _ => V k
  have he : V i = F i prev := WellFounded.fix_eq wellFounded_gt F i
  have eqn : (V i).val (n+1) = R n i i * (V i).val n + force i prev n := by
    rw [he]
    exact (step i prev).choose_spec n
  change (V i).val (n+1) = ∑ k, R n i k * (V k).val n
  rw [eqn,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := (Finset.mem_erase.mp hk).1
  unfold part
  split_ifs with hi
  · rfl
  · rw [hR n i k (lt_of_le_of_ne (le_of_not_gt hi) hk'),zero_mul]

theorem columns (R : ℤ → Fin d → Fin d → ℝ) (l : Fin d → ℝ) (D : Fin d → ℤ → ℝ)
    (hR : ∀ n i j, j < i → R n i j = 0) (hb : ∀ i j, ∃ C, ∀ n, |R n i j| ≤ C)
    (hd : ∀ i, (∀ n, 0 < D i n) ∧ (∀ n, D i (n+1) = R n i i * D i n) ∧
      growth (D i) (l i) ∧ growth (fun n => (D i n)⁻¹) (-l i)) :
    ∃ Q : ℤ → Fin d → Fin d → ℝ, (∀ n i j, j < i → Q n i j = 0) ∧
      (∀ n i, Q n i i = D i n) ∧ (∀ i j, growth (fun n => Q n i j) (l j)) ∧
      (∀ n i j, Q (n+1) i j = ∑ k, R n i k * Q n k j) := by
  choose y hz he hg hf using one_column R l D hR hb hd
  exact ⟨fun n i j => y j i n,fun n i j => hz j n i,fun n i => he i n,
    fun i j => hg j i,fun n i j => hf j n i⟩

#print axioms columns
end Closing.MET
