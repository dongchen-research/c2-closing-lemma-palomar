module

public import ClosingVerification.SaddleGraph

@[expose] public section
/-! From estimates on the two blocks to the invariant graph. -/
noncomputable section
namespace Closing.Saddle
open scoped NNReal

variable {S U : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]
variable [NormedSpace ℝ S] [NormedSpace ℝ U]
variable {A : S →L[ℝ] S} {B : U ≃L[ℝ] U} {f : S × U → S} {g : S × U → U}
variable {s : ℝ} {a b ε K : ℝ≥0}

theorem gap_estimates (hs : 0 < s) (hk : K < 1)
    (ha : ‖A‖ ≤ a) (hb : ‖(B.symm : U →L[ℝ] U)‖ ≤ b)
    (h₀ : f 0 = 0) (h₁ : g 0 = 0) (lf : LipschitzWith ε f) (lg : LipschitzWith ε g)
    (left : (a:ℝ) + ε ≤ K*s) (right : (b:ℝ)*(s+ε) ≤ K) :
    Gap s K (forward A f) (backward B g) := by
  refine ⟨hs,hk,by simp [forward,h₀],by simp [backward,h₁],?_,?_⟩
  · exact fun x y => (forward_bound ha lf x y).trans
      (mul_le_mul_of_nonneg_right left dist_nonneg)
  · intro x y u v
    let D := max (dist x y) (dist u v/s)
    have hD : 0 ≤ D := le_trans dist_nonneg (le_max_left _ _)
    have huv : dist u v ≤ s*D := by
      rw [mul_comm]
      exact (div_le_iff₀ hs).mp (le_max_right _ _)
    calc
      _ ≤ (b:ℝ) * (dist u v + (ε:ℝ)*dist x y) := backward_bound hb lg x y u v
      _ ≤ (b:ℝ) * (s*D + (ε:ℝ)*D) :=
        mul_le_mul_of_nonneg_left (add_le_add huv
          (mul_le_mul_of_nonneg_left (le_max_left _ _) ε.coe_nonneg)) b.coe_nonneg
      _ ≤ _ := by
        rw [← add_mul,← mul_assoc]
        exact mul_le_mul_of_nonneg_right right hD

theorem step_iff (p q : S × U) :
    q = step A B f g p ↔ q.1 = forward A f p ∧ p.2 = backward B g (p,q.2) := by
  rw [Prod.ext_iff]
  change _ ∧ q.2 = B p.2 + g p ↔ _ ∧ p.2 = B.symm (q.2 - g p)
  rw [B.eq_symm_apply,eq_sub_iff_add_eq,eq_comm (a := B _ + _)]
  rfl

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem growth_succ (hs : 0 < s) (P : ℕ → S × U) :
    Growth s (fun i => P (i+1)) ↔ Growth s P := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨max ‖P 0‖ (c/s),?_⟩
    intro i
    cases i with
    | zero => simp
    | succ i =>
      refine (hc i).trans ?_
      rw [pow_succ,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_comm]
      exact (div_le_iff₀ hs).mp (le_max_right _ _)
  · rintro ⟨c,hc⟩
    exact ⟨s*c,fun i => (hc (i+1)).trans_eq (by rw [pow_succ,mul_assoc])⟩

variable [CompleteSpace S] [CompleteSpace U]

theorem Gap.criterion (a : Gap s K (forward A f) (backward B g)) (p : S × U) :
    p.2 = a.graph p.1 ↔ Growth s (fun i => (step A B f g)^[i] p) := by
  rw [a.on_graph]
  constructor
  · rintro ⟨P,hP,ho,hg⟩
    have he : (fun i => (step A B f g)^[i] p) = P := by
      funext i
      induction i with
      | zero => exact hP.symm
      | succ i ih =>
        rw [Function.iterate_succ_apply',ih]
        exact ((step_iff _ _).mpr (ho i)).symm
    rw [he]
    exact hg
  · intro hg
    exact ⟨_,rfl,fun i => (step_iff _ _).mp (Function.iterate_succ_apply' _ _ _),hg⟩

theorem Gap.invariant (a : Gap s K (forward A f) (backward B g)) (p : S × U) :
    (step A B f g p).2 = a.graph (step A B f g p).1 ↔ p.2 = a.graph p.1 := by
  rw [a.criterion,a.criterion]
  exact growth_succ a.pos (fun i => (step A B f g)^[i] p)

theorem Gap.origin (a : Gap s K (forward A f) (backward B g)) : a.graph 0 = 0 := by
  have hz (i : ℕ) : ((0 : ℕ → S × U) (i+1)).1 = forward A f (0,0) ∧
      ((0 : ℕ → S × U) i).2 = backward B g ((0,0),0) := ⟨a.g0.symm,a.h0.symm⟩
  exact ((a.on_graph (0,0)).mpr ⟨0,rfl,hz,0,fun i => by simp⟩).symm

/-- Uniformly small slopes for small remainders, with the rates held fixed. -/
theorem Gap.small_lip (gap : Gap s K (forward A f) (backward B g))
    (hb : ‖(B.symm : U →L[ℝ] U)‖ ≤ b) (lg : LipschitzWith ε g)
    (hs : (b:ℝ)*s < 1) (x y : S) :
    dist (gap.graph x) (gap.graph y) ≤
      (b:ℝ)*ε / (1-(b:ℝ)*s) * dist x y := by
  let c := (b:ℝ)*ε / (1-(b:ℝ)*s)
  have hc : 0 ≤ c := div_nonneg (by positivity) (by linarith)
  have hb' : 0 ≤ (b:ℝ)*s := mul_nonneg b.coe_nonneg gap.pos.le
  have hc' : c * (1-(b:ℝ)*s) = b*ε := div_mul_cancel₀ _ (by linarith)
  have hd (x y : S) : dist (x,gap.graph x) (y,gap.graph y) = dist x y := by
    rw [Prod.dist_eq,max_eq_left]
    exact (gap.graph_lipschitz.dist_le_mul _ _).trans
      (mul_le_of_le_one_left dist_nonneg (show (K:ℝ) ≤ 1 from gap.lt.le))
  have stepBound (x y : S) :
      dist (forward A f (x,gap.graph x)) (forward A f (y,gap.graph y)) ≤ s*dist x y := by
    apply (gap.stable _ _).trans
    rw [hd]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left gap.pos.le (show (K:ℝ) ≤ 1 from gap.lt.le)) dist_nonneg
  have he (x : S) : gap.graph x =
      backward B g ((x,gap.graph x), gap.graph (forward A f (x,gap.graph x))) := by
    have hh := (step_iff (A := A) (B := B) (f := f) (g := g) (x,gap.graph x) _).mp rfl
    exact hh.2.trans (congrArg (fun u => backward B g ((x,gap.graph x),u))
      ((gap.invariant _).mpr rfl))
  have H (n : ℕ) (x y : S) :
      dist (gap.graph x) (gap.graph y) ≤ (c + ((b:ℝ)*s)^n) * dist x y := by
    induction n generalizing x y with
    | zero =>
      rw [pow_zero]
      exact (gap.graph_lipschitz.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_right (by linarith [show (K:ℝ)<1 from gap.lt]) dist_nonneg)
    | succ n ih =>
      rw [he x, he y]
      apply (backward_bound hb lg _ _ _ _).trans
      rw [hd]
      have he' := (ih _ _).trans (mul_le_mul_of_nonneg_left (stepBound x y)
        (add_nonneg hc (pow_nonneg hb' n)))
      refine (mul_le_mul_of_nonneg_left (add_le_add he' le_rfl) b.coe_nonneg).trans_eq ?_
      rw [pow_succ]
      linarith only [congrArg (fun t : ℝ => t * dist x y) hc']
  have ht := ((tendsto_const_nhds (x := c)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hb' hs)).mul_const (dist x y)
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun n => H n x y)

#print axioms Gap.invariant
#print axioms Gap.small_lip
end Closing.Saddle

