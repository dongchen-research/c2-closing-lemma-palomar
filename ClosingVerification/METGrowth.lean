module

public import ClosingVerification.METScalarBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
/-! Finite sums and extraction of logarithmic rates from bounds valid at
all integer times. The two directions use the same change of basis. -/
noncomputable section
open Filter Topology
namespace Closing.MET
set_option maxHeartbeats 1000000
variable {u v : ℤ → ℝ} {a b : ℝ}

theorem growth.dom (hu : growth u a) (h : ∀ n, |v n| ≤ |u n|) : growth v a := by
  intro ε hε
  obtain ⟨C,hC,h'⟩ := hu ε hε
  exact ⟨C,hC,fun n => (h n).trans (h' n)⟩

theorem growth_abs (hu : growth u a) : growth (fun n => |u n|) a :=
  hu.dom fun _ => by simp

theorem growth_bdd (h : ∃ C, ∀ n, |u n| ≤ C) : growth u 0 := by
  obtain ⟨C,hC⟩ := h
  intro ε hε
  refine ⟨max 1 C,one_pos.trans_le (le_max_left _ _),fun n => ?_⟩
  apply (hC n).trans
  apply (le_max_right 1 C).trans
  apply le_mul_of_one_le_right (zero_le_one.trans (le_max_left 1 C))
  exact Real.one_le_exp_iff.mpr (by rw [zero_mul,zero_add]; positivity)

theorem growth_const (c : ℝ) : growth (fun _ => c) 0 := growth_bdd ⟨|c|,fun _ => le_rfl⟩

theorem growth_zero (l : ℝ) : growth (fun _ => 0) l := by
  intro ε _
  exact ⟨1,one_pos,fun n => by simp only [abs_zero,one_mul]; exact (Real.exp_pos _).le⟩

theorem growth_sum {ι : Type} (s : Finset ι) {f : ι → ℤ → ℝ}
    (h : ∀ i ∈ s, growth (f i) a) : growth (fun n => ∑ i ∈ s, f i n) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using growth_zero a
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem growth_sub (hu : growth u a) (hv : growth v a) :
    growth (fun n => u n - v n) a := by
  simp only [sub_eq_add_neg]
  exact hu.add (hv.dom fun n => by simp)

theorem growth_reverse (hu : growth u a) : growth (fun n => u (-n)) (-a) := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := hu ε hε
  exact ⟨C,hC, fun n => by simpa using h (-n)⟩

/-- On nonnegative times an upper exponential rate can be increased. -/
theorem growth_cut (hu : growth u a) (h : a ≤ b) :
    growth (fun n => if 0 ≤ n then u n else 0) b := by
  intro ε hε
  obtain ⟨C,hC,h'⟩ := hu ε hε
  refine ⟨C,hC,fun n => ?_⟩
  dsimp only
  split_ifs with hn
  · have hn' : 0 ≤ (n : ℝ) := by exact_mod_cast hn
    apply (h' n).trans
    gcongr
  · rw [abs_zero]; exact (mul_pos hC (Real.exp_pos _)).le

theorem growth_upper (hu : growth u a) (hp : ∀ n : ℕ, 0 < u n) (h : a < b) :
    ∀ᶠ n : ℕ in atTop, Real.log (u n) / n < b := by
  let ε := (b-a)/2
  have he : 0 < ε := half_pos (sub_pos.mpr h)
  obtain ⟨C,hC,h'⟩ := hu ε he
  have ht : Tendsto (fun n : ℕ => Real.log C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds he), eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hl := (div_lt_iff₀ hn').mp hn
  have h1 := h' (n:ℤ)
  rw [abs_of_pos (hp n),Int.cast_natCast,abs_of_pos hn'] at h1
  have h2 := Real.log_le_log (hp n) h1
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at h2
  apply (div_lt_iff₀ hn').mpr
  dsimp [ε] at *
  linarith

theorem growth_limit (hu : growth u a) (hv : growth (fun n => (u n)⁻¹) (-a))
    (hp : ∀ n : ℕ, 0 < u n) :
    Tendsto (fun n : ℕ => Real.log (u n) / n) atTop (𝓝 a) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => growth_upper hu hp hb⟩
  filter_upwards [growth_upper hv (fun n => inv_pos.mpr (hp n)) (neg_lt_neg hb)] with n h
  rwa [Real.log_inv,neg_div,neg_lt_neg_iff] at h

end Closing.MET
