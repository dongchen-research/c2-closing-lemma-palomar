module

public import ClosingVerification.SaddleUniform

@[expose] public section
/-! Tangency of the invariant growth graph. The squared growth gap
controls the quadratic error, including for weights exceeding one. -/
noncomputable section
namespace Closing.Saddle
open scoped NNReal
open Filter Topology Asymptotics
variable {S U : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]
variable [NormedSpace ℝ S] [NormedSpace ℝ U]
variable {A : S →L[ℝ] S} {B : U ≃L[ℝ] U} {f : S × U → S} {g : S × U → U}
variable {s : ℝ} {b ε K : ℝ≥0}

theorem quadratic_remainder (h : ContDiff ℝ 2 g) (h₀ : g 0 = 0) (hd : fderiv ℝ g 0 = 0)
    (hdd : ∀ p, ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ ε) (p : S × U) :
    ‖g p‖ ≤ ε * ‖p‖^2 := by
  have hl : LipschitzWith ε (fderiv ℝ g) :=
    lipschitzWith_of_nnNorm_fderiv_le
      ((h.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) hdd
  have hb (x : S × U) (hx : x ∈ Metric.closedBall 0 ‖p‖) :
      ‖fderiv ℝ g x‖ ≤ ε * ‖p‖ := by
    have hx' : ‖x‖ ≤ ‖p‖ := by simpa [Metric.mem_closedBall] using hx
    have he := hl.norm_sub_le x 0
    rw [hd, sub_zero,sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left hx' ε.coe_nonneg)
  have ht := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.differentiable (by norm_num) x) hb (convex_closedBall _ _)
    (Metric.mem_closedBall_self (norm_nonneg p)) (show p ∈ Metric.closedBall 0 ‖p‖ by
      simp [Metric.mem_closedBall])
  simpa only [h₀,sub_zero,sq,mul_assoc] using ht

variable [CompleteSpace S] [CompleteSpace U]

theorem Gap.quadratic (gap : Gap s K (forward A f) (backward B g))
    (hb : ‖(B.symm : U →L[ℝ] U)‖ ≤ b) (h : ContDiff ℝ 2 g) (h₀ : g 0 = 0)
    (hd : fderiv ℝ g 0 = 0) (hdd : ∀ p, ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ ε)
    (hs : (b:ℝ)*s < 1) (hs' : (b:ℝ)*s^2 < 1) (x : S) :
    ‖gap.graph x‖ ≤ (b:ℝ)*ε / (1-(b:ℝ)*s^2) * ‖x‖^2 := by
  let c := (b:ℝ)*ε / (1-(b:ℝ)*s^2)
  have hc : 0 ≤ c := div_nonneg (by positivity) (by linarith)
  have hb' : 0 ≤ (b:ℝ)*s := mul_nonneg b.coe_nonneg gap.pos.le
  have hc' : c * (1-(b:ℝ)*s^2) = b*ε := div_mul_cancel₀ _ (by linarith)
  have hn (x : S) : ‖gap.graph x‖ ≤ ‖x‖ := by
    have ht := gap.graph_lipschitz.norm_sub_le x 0
    rw [gap.origin,sub_zero,sub_zero] at ht
    exact ht.trans (mul_le_of_le_one_left (norm_nonneg _) (show (K:ℝ) ≤ 1 from gap.lt.le))
  have hd' (x : S) : ‖(x,gap.graph x)‖ = ‖x‖ := by
    rw [Prod.norm_def,max_eq_left (hn x)]
  have stepBound (x : S) : ‖forward A f (x,gap.graph x)‖ ≤ s*‖x‖ := by
    have he := gap.stable (x,gap.graph x) 0
    rw [gap.g0,dist_zero_right,dist_zero_right,hd'] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left gap.pos.le (show (K:ℝ) ≤ 1 from gap.lt.le)) (norm_nonneg _))
  have hrec (x : S) : ‖gap.graph x‖ ≤
      b * (‖gap.graph (forward A f (x,gap.graph x))‖ + ε * ‖x‖^2) := by
    have hh := (step_iff (A := A) (B := B) (f := f) (g := g) (x,gap.graph x) _).mp rfl
    have he : gap.graph x =
        B.symm (gap.graph (forward A f (x,gap.graph x)) - g (x,gap.graph x)) :=
      hh.2.trans (congrArg (fun u => backward B g ((x,gap.graph x),u))
        ((gap.invariant _).mpr rfl))
    have hg := quadratic_remainder h h₀ hd hdd (x,gap.graph x)
    rw [hd'] at hg
    conv_lhs => rw [he]
    exact ((B.symm : U →L[ℝ] U).le_opNorm _).trans
      (mul_le_mul hb ((norm_sub_le _ _).trans (add_le_add le_rfl hg))
        (norm_nonneg _) b.coe_nonneg)
  have H (n : ℕ) (x : S) :
      ‖gap.graph x‖ ≤ c * ‖x‖^2 + ((b:ℝ)*s)^n * ‖x‖ := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero,one_mul]
      exact (hn x).trans (le_add_of_nonneg_left (by positivity))
    | succ n ih =>
      apply (hrec x).trans
      have he' := (ih _).trans (add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (stepBound x) 2) hc)
        (mul_le_mul_of_nonneg_left (stepBound x) (pow_nonneg hb' n)))
      refine (mul_le_mul_of_nonneg_left (add_le_add he' le_rfl) b.coe_nonneg).trans_eq ?_
      rw [pow_succ ((b:ℝ)*s) n]
      linarith only [congrArg (fun t : ℝ => t * ‖x‖^2) hc']
  have ht := (tendsto_const_nhds (x := c * ‖x‖^2)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hb' hs).mul_const ‖x‖)
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun n => H n x)

theorem Gap.tangent (gap : Gap s K (forward A f) (backward B g))
    (hb : ‖(B.symm : U →L[ℝ] U)‖ ≤ b) (h : ContDiff ℝ 2 g) (h₀ : g 0 = 0)
    (hd : fderiv ℝ g 0 = 0) (hdd : ∀ p, ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ ε)
    (hs : (b:ℝ)*s < 1) (hs' : (b:ℝ)*s^2 < 1) :
    HasFDerivAt gap.graph (0 : S →L[ℝ] U) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine IsLittleO.of_bound ?_
  intro c hc
  let R := (b:ℝ)*ε / (1-(b:ℝ)*s^2)
  have hv : ∀ᶠ x : S in 𝓝 0, R*‖x‖ < c :=
    (continuousAt_const.mul continuousAt_id.norm).eventually
      (eventually_lt_nhds (by simpa using hc : R*‖(0:S)‖ < c))
  filter_upwards [hv] with x hx
  simp [gap.origin]
  exact (gap.quadratic hb h h₀ hd hdd hs hs' x).trans (by
    change R * ‖x‖^2 ≤ c * ‖x‖
    rw [sq ‖x‖,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx.le (norm_nonneg _))

#print axioms Gap.tangent
end Closing.Saddle

