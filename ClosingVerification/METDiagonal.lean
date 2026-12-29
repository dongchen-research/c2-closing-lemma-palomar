module

public import ClosingVerification.METScalar
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section
/-! Solutions of the diagonal equations from Birkhoff averages. -/
noncomputable section
open Filter Function Topology
namespace Closing.MET
variable {Y : Type} [TopologicalSpace Y]

theorem ziter_nat (g : Y ≃ₜ Y) (y : Y) (n : ℕ) :
    (g ^ (n : ℤ)) y = g^[n] y := by
  rw [zpow_natCast]
  induction n with
  | zero => rw [pow_zero,Homeomorph.one_apply,iterate_zero_apply]
  | succ n ih => rw [pow_succ',Homeomorph.mul_apply,ih,iterate_succ_apply']

theorem ziter_neg (g : Y ≃ₜ Y) (y : Y) (n : ℕ) :
    (g ^ (-(n : ℤ))) y = g.symm^[n] y := by
  rw [zpow_neg,zpow_natCast,←inv_pow,Homeomorph.inv_def,←zpow_natCast]
  exact ziter_nat _ _ _

private theorem sum_shift {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, f k) / n) atTop (𝓝 l))
    (hb : ∃ C, ∀ n, |f n| ≤ C) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, f (k+1)) / n) atTop (𝓝 l) := by
  obtain ⟨C,hC⟩ := hb
  have hlim (c : ℝ) : Tendsto (fun n : ℕ => c / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-C)) (hlim C)
      (Eventually.of_forall fun n => div_le_div_of_nonneg_right (abs_le.mp (hC n)).1
        (Nat.cast_nonneg _))
      (Eventually.of_forall fun n => div_le_div_of_nonneg_right (abs_le.mp (hC n)).2
        (Nat.cast_nonneg _))
  have hu := (h.add hzero).sub (hlim (f 0))
  rw [add_zero,sub_zero] at hu
  refine hu.congr' (Eventually.of_forall fun n => ?_)
  dsimp
  rw [←add_div,←Finset.sum_range_succ,Finset.sum_range_succ',add_div,add_sub_cancel_right]

theorem diagonal (g : Y ≃ₜ Y) (y : Y) (a : Y → ℝ) (ha : ∀ z, 0 < a z) (l : ℝ)
    (hf : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, Real.log (a (g^[k] y))) / n)
      atTop (𝓝 l))
    (hr : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, Real.log (a (g.symm^[k] y))) / n)
      atTop (𝓝 l)) (hb : ∃ C, ∀ z, |Real.log (a z)| ≤ C) :
    ∃ d : ℤ → ℝ, (∀ n, 0 < d n) ∧ (∀ n, d (n+1) = a ((g ^ n) y) * d n) ∧
      growth d l ∧ growth (fun n => (d n)⁻¹) (-l) := by
  let w (n : ℤ) := Real.log (a ((g ^ n) y))
  let d (n : ℤ) := Real.exp (finitePrimitive w n)
  have hp (n : ℤ) : 0 < d n := Real.exp_pos _
  refine ⟨d,hp,fun n => ?_,growth_of_limits hp ?_ ?_⟩
  · dsimp [d]
    rw [finitePrimitive_succ,add_comm,Real.exp_add,show Real.exp (w n) = _ from Real.exp_log (ha _)]
  · refine hf.congr' (Eventually.of_forall fun n => ?_)
    dsimp [d]
    rw [Real.log_exp,finitePrimitive,Int.toNat_natCast,show (-(n:ℤ)).toNat = 0 by omega,
      Finset.range_zero,Finset.sum_empty,sub_zero]
    simp only [w,ziter_nat]
  · obtain ⟨C,hC⟩ := hb
    have hl := sum_shift (f := fun k => Real.log (a (g.symm^[k] y))) hr ⟨C,fun _ => hC _⟩
    refine hl.neg.congr' (Eventually.of_forall fun n => ?_)
    dsimp [d]
    rw [Real.log_exp,finitePrimitive,neg_neg,Int.toNat_natCast,show (-(n:ℤ)).toNat = 0 by omega,
      Finset.range_zero,Finset.sum_empty,zero_sub,neg_div]
    have hw (i : ℕ) : w (-(i:ℤ)-1) = Real.log (a (g.symm^[i+1] y)) := by
      rw [show -(i:ℤ)-1 = -((i+1:ℕ) : ℤ) by omega]
      exact congrArg (fun b => Real.log (a b)) (ziter_neg _ _ _)
    simp only [hw,Function.iterate_succ_apply]

#print axioms diagonal
end Closing.MET
