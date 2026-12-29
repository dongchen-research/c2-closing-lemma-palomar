module

public import ClosingVerification.METScalarBase
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! Elementary rules for two-sided growth bounds. -/
noncomputable section
open Filter Topology
namespace Closing.MET

variable {x y : ℤ → ℝ} {l m : ℝ}

theorem growth.add (hx : growth x l) (hy : growth y l) : growth (fun n => x n + y n) l := by
  intro ε hε
  obtain ⟨C,hC,hx'⟩ := hx ε hε
  obtain ⟨D,hD,hy'⟩ := hy ε hε
  refine ⟨C+D,add_pos hC hD,fun n => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hx' n) (hy' n))

theorem growth.mul (hx : growth x l) (hy : growth y m) :
    growth (fun n => x n * y n) (l+m) := by
  intro ε hε
  obtain ⟨C,hC,hx'⟩ := hx (ε/2) (half_pos hε)
  obtain ⟨D,hD,hy'⟩ := hy (ε/2) (half_pos hε)
  refine ⟨C*D,mul_pos hC hD,fun n => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (hx' n) (hy' n) (abs_nonneg _) (mul_pos hC (Real.exp_pos _)).le).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.exp_add]
  congr 2
  ring

theorem growth.translate (hx : growth x l) (k : ℤ) : growth (fun n => x (n+k)) l := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := hx ε hε
  refine ⟨C * Real.exp (l*k + ε*|(k:ℝ)|),mul_pos hC (Real.exp_pos _),fun n => (h _).trans ?_⟩
  rw [mul_assoc,← Real.exp_add,Int.cast_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (abs_add_le (n:ℝ) k) hε.le]

theorem growth.shift (hx : growth x l) : growth (fun n => x (n+1)) l :=
  hx.translate 1

private theorem one_bound {d : ℕ → ℝ} {v : ℝ} (hp : ∀ n, 0 < d n)
    (hf : Tendsto (fun n : ℕ => Real.log (d n) / n) atTop (𝓝 v)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |d n| ≤ C * Real.exp (v * n + ε * n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hf.eventually (gt_mem_nhds (lt_add_of_pos_right v hε))).and (eventually_gt_atTop 0))
  let b (n : ℕ) := |d n| / Real.exp (v * n + ε * n)
  obtain ⟨C,hC⟩ := ((Set.finite_Iio N).image b).bddAbove
  refine ⟨max 1 C,lt_of_lt_of_le one_pos (le_max_left _ _),fun n => ?_⟩
  rcases lt_or_ge n N with h|h
  · exact (div_le_iff₀ (Real.exp_pos _)).mp
      ((show b n ≤ C from hC ⟨n,h,rfl⟩).trans (le_max_right _ _))
  obtain ⟨hh,hp'⟩ := hN n h
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hp'
  have hlog := (div_lt_iff₀ hpos).mp hh
  rw [add_mul] at hlog
  apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
  rw [abs_of_pos (hp n), ← Real.exp_log (hp n)]
  exact Real.exp_le_exp.mpr hlog.le

private theorem both_bounds {d : ℤ → ℝ} {v : ℝ} (hp : ∀ n, 0 < d n)
    (hf : Tendsto (fun n : ℕ => Real.log (d n) / n) atTop (𝓝 v))
    (hr : Tendsto (fun n : ℕ => Real.log (d (-(n:ℤ))) / n) atTop (𝓝 (-v))) :
    growth d v := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := one_bound (d := fun n : ℕ => d n) (fun n => hp _) hf ε hε
  obtain ⟨D,_,h'⟩ := one_bound (d := fun n : ℕ => d (- (n:ℤ))) (fun n => hp _) hr ε hε
  refine ⟨max C D,hC.trans_le (le_max_left _ _),fun n => ?_⟩
  obtain ⟨i,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    exact (h i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · rw [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i),
      mul_neg,← neg_mul]
    exact (h' i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

theorem growth_of_limits {d : ℤ → ℝ} {v : ℝ} (hp : ∀ n, 0 < d n)
    (hf : Tendsto (fun n : ℕ => Real.log (d n) / n) atTop (𝓝 v))
    (hr : Tendsto (fun n : ℕ => Real.log (d (-(n:ℤ))) / n) atTop (𝓝 (-v))) :
    growth d v ∧ growth (fun n => (d n)⁻¹) (-v) := by
  refine ⟨both_bounds hp hf hr,both_bounds (fun n => inv_pos.mpr (hp n)) ?_ ?_⟩
  · simpa only [Real.log_inv,neg_div] using hf.neg
  · simpa only [Real.log_inv,neg_div] using hr.neg

end Closing.MET
