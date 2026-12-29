module

public import ClosingVerification.METScalarBounds

@[expose] public section
/-! Variation of constants in both time directions.
After dividing the unknown by the diagonal solution, one has to find a
primitive of a sequence with given exponential rate. For a negative
rate, sum the future tail. For a positive rate, reverse time. For rate
zero, use the primitive that vanishes at time 0. -/
noncomputable section
open Filter Topology
namespace Closing.MET
set_option maxHeartbeats 1000000

variable {w : ℤ → ℝ} {r : ℝ}

private def tail (w : ℤ → ℝ) (n : ℤ) : ℝ := ∑' k : ℕ, w (n+k)

private theorem tail_bound (hw : growth w r) (hr : r < 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ, Summable (fun k : ℕ => w (n+k)) ∧
      |tail w n| ≤ C * Real.exp (r*n + ε*|(n : ℝ)|) := by
  let δ := min ε (-r/2)
  have hδ : 0 < δ := lt_min hε (half_pos (neg_pos.mpr hr))
  have hδ' : δ ≤ ε := min_le_left _ _
  have hr' : r + δ < 0 := by linarith only [hr,show δ ≤ -r/2 from min_le_right _ _]
  let q := Real.exp (r+δ)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr hr'
  have hp : 0 < q := Real.exp_pos _
  obtain ⟨D,hD,h⟩ := hw δ hδ
  refine ⟨D * (1-q)⁻¹, mul_pos hD (inv_pos.mpr (sub_pos.mpr hq)), fun n => ?_⟩
  let B := D * Real.exp (r*n + ε*|(n : ℝ)|)
  have hb (k : ℕ) : ‖w (n+k)‖ ≤ B * q^k := by
    rw [Real.norm_eq_abs]
    refine (h _).trans ?_
    dsimp [B,q]
    rw [mul_assoc,← Real.exp_natCast_mul,← Real.exp_add,Int.cast_add,Int.cast_natCast]
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply Real.exp_le_exp.mpr
    have ht := abs_add_le (n:ℝ) (k:ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)] at ht
    linarith only [mul_le_mul_of_nonneg_left ht hδ.le,
      mul_le_mul_of_nonneg_right hδ' (abs_nonneg (n:ℝ))]
  have hsum := (summable_geometric_of_lt_one hp.le hq).mul_left B
  have habs : Summable (fun k : ℕ => ‖w (n+k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  refine ⟨Summable.of_norm_bounded hsum hb, ?_⟩
  unfold tail
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm habs).trans ((habs.tsum_le_tsum hb hsum).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one hp.le hq]
  dsimp [B]
  ring

private theorem primitive_neg (hw : growth w r) (hr : r < 0) :
    ∃ z : ℤ → ℝ, (∀ n, z (n+1) = z n + w n) ∧ growth z r := by
  refine ⟨fun n => -tail w n, fun n => ?_,fun ε hε => ?_⟩
  · obtain ⟨_,_,h⟩ := tail_bound hw hr 1 one_pos
    have hs : tail w n = w n + tail w (n+1) := by
      unfold tail
      rw [(h n).1.tsum_eq_zero_add]
      simp only [Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one]
      congr 1
      apply tsum_congr
      intro k
      congr 1
      omega
    change -tail w (n+1) = -tail w n + w n
    rw [hs]
    ring
  · obtain ⟨C,hC,h⟩ := tail_bound hw hr ε hε
    exact ⟨C,hC,fun n => (abs_neg _).trans_le (h n).2⟩

private theorem reverse_sign (hw : growth w r) : growth (fun n => -w (-n)) (-r) := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := hw ε hε
  refine ⟨C,hC,fun n => ?_⟩
  rw [abs_neg]
  simpa only [Int.cast_neg,abs_neg,mul_neg,neg_mul] using h (-n)

private theorem primitive_pos (hw : growth w r) (hr : 0 < r) :
    ∃ z : ℤ → ℝ, (∀ n, z (n+1) = z n + w n) ∧ growth z r := by
  obtain ⟨z,hz,hz'⟩ := primitive_neg ((reverse_sign hw).shift) (neg_neg_of_pos hr)
  refine ⟨fun n => z (-n),fun n => ?_,fun ε hε => ?_⟩
  · have he := hz (-(n+1))
    rw [show -(n+1)+1 = -n by omega,neg_neg] at he
    linarith
  · obtain ⟨C,hC,h⟩ := hz' ε hε
    refine ⟨C,hC,fun n => ?_⟩
    simpa only [Int.cast_neg,abs_neg,neg_mul_neg] using h (-n)

def finitePrimitive (w : ℤ → ℝ) (n : ℤ) : ℝ :=
  (∑ i ∈ Finset.range n.toNat, w i) - ∑ i ∈ Finset.range (-n).toNat, w (- (i:ℤ)-1)

theorem finitePrimitive_succ (w : ℤ → ℝ) (n : ℤ) :
    finitePrimitive w (n+1) = finitePrimitive w n + w n := by
  unfold finitePrimitive
  by_cases h : 0 ≤ n
  · rw [show (n+1).toNat = n.toNat+1 by omega,show (-(n+1)).toNat = 0 by omega,
      show (-n).toNat = 0 by omega,Finset.sum_range_succ,Int.toNat_of_nonneg h]
    ring
  · rw [show (-n).toNat = (-(n+1)).toNat+1 by omega, show (n+1).toNat = 0 by omega,
      show n.toNat = 0 by omega,Finset.sum_range_succ,
      show - ((-(n+1)).toNat:ℤ)-1 = n by omega]
    ring

private theorem primitive_zero (hw : growth w 0) :
    ∃ z : ℤ → ℝ, (∀ n, z (n+1) = z n + w n) ∧ growth z 0 := by
  let z := finitePrimitive w
  have hz (n : ℤ) : z (n+1) = z n + w n := finitePrimitive_succ w n
  refine ⟨z,hz,fun ε hε => ?_⟩
  obtain ⟨C,hC,h⟩ := hw ε hε
  let q := Real.exp ε
  have hq : 1 < q := Real.one_lt_exp_iff.mpr hε
  let D := C*q/(q-1)
  have hq' := sub_pos.mpr hq
  have hD : 0 < D := div_pos (mul_pos hC (one_pos.trans hq)) hq'
  have hD' : D + C*q = D*q := by
    have he : D * (q-1) = C*q := div_mul_cancel₀ _ hq'.ne'
    linarith
  have step (a b c : ℝ) (ha : |a| ≤ D*b) (hc : |c| ≤ C*(b*q))
      (hb : 0 ≤ b) : |a| + |c| ≤ D * (b*q) := by
    rw [← mul_assoc C, mul_right_comm C, ← mul_assoc D, mul_right_comm D] at *
    exact (add_le_add ha hc).trans_eq (by rw [← add_mul,hD'])
  refine ⟨D,hD,fun n => ?_⟩
  simp only [zero_mul, zero_add] at h ⊢
  induction n using Int.induction_on with
  | zero => simpa [z,finitePrimitive] using hD.le
  | succ i ih =>
    rw [hz, Int.cast_add,Int.cast_natCast, Int.cast_one,
        abs_of_nonneg (show (0:ℝ) ≤ i + 1 by positivity),mul_add,mul_one,Real.exp_add]
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i)] at ih
    have hk := h i
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i)] at hk
    apply (abs_add_le _ _).trans
    apply step _ _ _ ih _ (Real.exp_pos _).le
    exact hk.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Real.exp_pos _).le hq.le) hC.le)
  | pred i ih =>
    have he := hz (-(i : ℤ)-1)
    rw [sub_add_cancel] at he
    rw [show z (- (i:ℤ)-1) = z (- (i:ℤ))-w (- (i:ℤ)-1) by linarith only [he]]
    have hk := h (- (i:ℤ)-1)
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i)] at ih
    rw [Int.cast_sub, Int.cast_neg,Int.cast_natCast,Int.cast_one,
      abs_of_nonpos (show - (i:ℝ)-1 ≤ 0 by linarith [Nat.cast_nonneg (α:=ℝ) i]),
      neg_sub,sub_neg_eq_add,add_comm (1:ℝ),mul_add,mul_one,Real.exp_add] at hk ⊢
    exact (abs_sub _ _).trans (step _ _ _ ih hk (Real.exp_pos _).le)

private theorem primitive (hw : growth w r) :
    ∃ z : ℤ → ℝ, (∀ n, z (n+1) = z n + w n) ∧ growth z r := by
  rcases lt_trichotomy r 0 with h|h|h
  · exact primitive_neg hw h
  · subst r
    exact primitive_zero hw
  · exact primitive_pos hw h

/-- Solve the scalar nonautonomous equation without increasing the
exponential upper rates of the forcing in either time direction. -/
theorem scalar {a d h : ℤ → ℝ} {l m : ℝ} (hp : ∀ n, 0 < d n)
    (hd : ∀ n, d (n+1) = a n * d n) (hf : growth d l)
    (hr : growth (fun n => (d n)⁻¹) (-l)) (hh : growth h m) :
    ∃ x : ℤ → ℝ, (∀ n, x (n+1) = a n * x n + h n) ∧ growth x m := by
  obtain ⟨z,hz,hz'⟩ := primitive (hh.mul hr.shift)
  refine ⟨fun n => z n * d n,fun n => ?_,?_⟩
  · change z (n+1) * d (n+1) = a n * (z n * d n) + h n
    rw [hz, add_mul, mul_assoc, inv_mul_cancel₀ (hp _).ne',mul_one,hd]
    ring
  · simpa only [add_assoc,neg_add_cancel,add_zero] using hz'.mul hf

#print axioms scalar
end Closing.MET
