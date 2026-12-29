module

public import ClosingVerification.LinkHessian

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Rescaling the solved link, including both free fast ends. The
normalization of the scalar output costs one inverse factor of p,
whereas each of the two input directions contributes a factor q
when the end rate lies between zero and q. -/
noncomputable section
namespace Closing.LinkRound
open Filter Topology
set_option maxHeartbeats 900000

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem normalize_deriv (p x : ℝ) : HasDerivAt (Data.normalize p) (1/p) x := by
  simpa only [neg_div,neg_neg] using!
    ((((hasDerivAt_id' x).const_sub 1).div_const p).const_sub 1)

theorem second_normalize (p x : ℝ) : second (Data.normalize p) x = 0 := by
  have he : fderiv ℝ (Data.normalize p) =
      fun _ => ContinuousLinearMap.toSpanSingleton ℝ (1/p) :=
    funext fun y => (normalize_deriv p y).hasFDerivAt.fderiv
  rw [second,he,fderiv_const_apply]

theorem normalize_smooth (p : ℝ) : ContDiff ℝ 2 (Data.normalize p) := by
  unfold Data.normalize
  simp only [div_eq_mul_inv]
  fun_prop

/-- Exact bilinear Hessian after linear input scaling and scalar output
normalization. This also handles the degenerate input rates. -/
theorem second_rescale (p : ℝ) (L : E →L[ℝ] F) {f : F → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f (L x)) (v w : E) :
    second (Data.normalize p ∘ (f ∘ L)) x v w =
      second f (L x) (L v) (L w) / p := by
  have h : ContDiffAt ℝ 2 (f ∘ L) x := hf.comp x L.contDiff.contDiffAt
  rw [second_comp (normalize_smooth p).contDiffAt h,second_normalize,
    (normalize_deriv p _).hasFDerivAt.fderiv,second_comp hf L.contDiff.contDiffAt,
    second_linear,L.fderiv]
  simp [div_eq_mul_inv]

theorem norm_second_rescale (p : ℝ) {L : E →L[ℝ] F} {f : F → ℝ} {x : E} {a : ℝ}
    (hf : ContDiffAt ℝ 2 f (L x)) (hl : ‖L‖ ≤ a) :
    ‖second (Data.normalize p ∘ (f ∘ L)) x‖ ≤ a^2 / |p| * ‖second f (L x)‖ := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hl
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [second_rescale p L hf,norm_div,Real.norm_eq_abs p]
  have h (z : E) : ‖L z‖ ≤ a * ‖z‖ :=
    (L.le_opNorm z).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  have hb := (norm_second f (L x) (L v) (L w)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (h v) (by positivity))
      (h w) (by positivity) (by positivity))
  exact (div_le_div_of_nonneg_right hb (abs_nonneg p)).trans_eq (by ring)

/-- Subtracting the identity in the scalar tuning displacement leaves
the second derivative unchanged. -/
theorem deriv_deriv_displacement {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun y => f y - y)) x = second f x 1 1 := by
  have hd : deriv (fun y => f y - y) =ᶠ[𝓝 x] fun y => deriv f y - 1 := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact ((hy.differentiableAt (by norm_num)).hasDerivAt.sub (hasDerivAt_id' y)).deriv
  rw [hd.deriv_eq,deriv_sub_const]
  have hh := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he := hh.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x)
  change fderiv ℝ (fun y => fderiv ℝ f y 1) x 1 = _
  rw [he.fderiv]
  simp [second]

end

variable {S U A B : Type*}
  [NormedAddCommGroup S] [NormedAddCommGroup U] [NormedSpace ℝ S] [NormedSpace ℝ U]
  [MetricSpace A] [MetricSpace B]

def endLinear (q δ : ℝ) : Triple S U →L[ℝ] Triple S U :=
  (q • ContinuousLinearMap.id ℝ ℝ).prodMap (δ • ContinuousLinearMap.id ℝ (S × U))

theorem endLinear_apply (q δ : ℝ) (z : Triple S U) : endLinear q δ z = endData q δ z := rfl

theorem norm_endLinear (q δ : ℝ) :
    ‖endLinear (S := S) (U := U) q δ‖ ≤ max |q| |δ| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (abs_nonneg _))
  intro z
  change max ‖q*z.1‖ ‖δ • z.2‖ ≤ max |q| |δ| * max ‖z.1‖ ‖z.2‖
  rw [norm_smul,norm_mul,Real.norm_eq_abs q,Real.norm_eq_abs δ]
  have h : 0 ≤ max |q| |δ| := le_max_of_le_left (abs_nonneg _)
  exact max_le (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) h)
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) h)

namespace Data

def scaled (d : Data S U A B) (p q δ : ℝ) (z : Triple S U) :=
  normalize p (d.output (endData q δ z))

def curvature (d : Data S U A B) (z : Triple S U) :=
  2304 * ‖second d.residualMap (d.graph z)‖ +
    36 * ‖second (Function.uncurry d.terminal) (d.graph z)‖

/-- All regularity assumptions concern just the unscaled matching
problem at the indicated boundary point. -/
structure Regular (d : Data S U A B) (z : Triple S U) : Prop where
  solves : d.Solves z (d.solution z)
  inside : d.tube ∈ 𝓝 (d.graph z)
  matching : ContDiffAt ℝ 2 d.residualMap (d.graph z)
  terminal : ContDiffAt ℝ 2 (Function.uncurry d.terminal) (d.graph z)

variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ U]
  {d : Data S U A B} {z : Triple S U} {p q δ r x : ℝ}

theorem Bounds.smooth_scaled (h : d.Bounds) (hr : d.Regular (endData q δ z)) (p : ℝ) :
    ContDiffAt ℝ 2 (d.scaled p q δ) z := by
  let L := endLinear (S := S) (U := U) q δ
  have hf : ContDiffAt ℝ 2 d.output (L z) :=
    (h.smooth_output hr.solves hr.inside hr.matching hr.terminal).1
  change ContDiffAt ℝ 2 (normalize p ∘ (d.output ∘ L)) z
  exact (normalize_smooth p).contDiffAt.comp z (hf.comp z L.contDiff.contDiffAt)

theorem Bounds.second_scaled_abs (h : d.Bounds) (hr : d.Regular (endData q δ z)) (p : ℝ) :
    ‖second (d.scaled p q δ) z‖ ≤ (max |q| |δ|)^2 / |p| * d.curvature (endData q δ z) := by
  let L := endLinear (S := S) (U := U) q δ
  have hf : ContDiffAt ℝ 2 d.output (L z) :=
    (h.smooth_output hr.solves hr.inside hr.matching hr.terminal).1
  have hb := h.second_output hr.solves hr.inside hr.matching hr.terminal
  change ‖second (normalize p ∘ (d.output ∘ L)) z‖ ≤ _
  exact (norm_second_rescale p hf (norm_endLinear q δ)).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))

theorem Bounds.second_scaled (h : d.Bounds) (hr : d.Regular (endData q δ z))
    (hp : 0 < p) (hδ : 0 ≤ δ) (hq : δ ≤ q) :
    ‖second (d.scaled p q δ) z‖ ≤ q^2 / p * d.curvature (endData q δ z) := by
  simpa only [abs_of_pos hp,abs_of_nonneg hδ,abs_of_nonneg (hδ.trans hq),max_eq_left hq]
    using h.second_scaled_abs hr p

theorem Bounds.second_next (h : d.Bounds) (hr : d.Regular (central S U r x))
    (hr₀ : 0 < r) : |deriv (deriv (d.next r)) x| ≤ r * d.curvature (central S U r x) := by
  let L := (r • ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] S × U)
  have hl : ‖L‖ ≤ r := by
    apply ContinuousLinearMap.opNorm_le_bound _ hr₀.le
    intro y
    change ‖(r*y,(0:S × U))‖ ≤ _
    simp [Prod.norm_def,norm_mul,abs_of_pos hr₀]
    positivity
  have hf : ContDiffAt ℝ 2 d.output (L x) :=
    (h.smooth_output hr.solves hr.inside hr.matching hr.terminal).1
  let F := normalize r ∘ (d.output ∘ L)
  have hc : ContDiffAt ℝ 2 F x :=
    (normalize_smooth r).contDiffAt.comp x (hf.comp x L.contDiff.contDiffAt)
  have hb := h.second_output hr.solves hr.inside hr.matching hr.terminal
  have ht := (norm_second_rescale r hf hl).trans (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [abs_of_pos hr₀,show r^2 / r = r by field_simp] at ht
  change |deriv (deriv (fun y => F y - y)) x| ≤ _
  rw [deriv_deriv_displacement hc,← Real.norm_eq_abs]
  exact (norm_second F x 1 1).trans (by simpa only [norm_one,mul_one] using! ht)

/-- The two rate inequalities imply the factor 8r uniformly, with no
comparison of powers of p and q. -/
theorem rate_bound (hr : 0 < r) (hp : r/2 ≤ p) (hq : 0 ≤ q) (hq' : q ≤ 2*r) :
    q^2 / p ≤ 8*r := by
  have hp' : 0 < p := (half_pos hr).trans_le hp
  rw [div_le_iff₀ hp']
  exact (pow_le_pow_left₀ hq hq' 2).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left hp hr.le])

theorem Bounds.second_scaled_estimate (h : d.Bounds) (hs : d.Regular (endData q δ z))
    (hr : 0 < r) (hp : r/2 ≤ p) (hδ : 0 ≤ δ) (hq : δ ≤ q) (hq' : q ≤ 2*r)
    {K M : ℝ}
    (hR : ‖second d.residualMap (d.graph (endData q δ z))‖ ≤ M)
    (hT : ‖second (Function.uncurry d.terminal) (d.graph (endData q δ z))‖ ≤ K) :
    ‖second (d.scaled p q δ) z‖ ≤ 8*r * (2304*M + 36*K) := by
  have ht : d.curvature (endData q δ z) ≤ 2304*M + 36*K :=
    add_le_add (mul_le_mul_of_nonneg_left hR (by norm_num))
      (mul_le_mul_of_nonneg_left hT (by norm_num))
  have hc : 0 ≤ d.curvature (endData q δ z) := by unfold curvature; positivity
  exact (h.second_scaled hs ((half_pos hr).trans_le hp) hδ hq).trans
    (mul_le_mul (rate_bound hr hp (hδ.trans hq) hq') ht hc (by positivity))

/-- Preserve a common Hessian bound K. The old scalar Hessian contributes
at most C K to the matching residual, and H bounds the remaining terms
from the regular passages and the two stable outputs. -/
theorem Bounds.second_scaled_propagate (h : d.Bounds) (hs : d.Regular (endData q δ z))
    (hr : 0 < r) (hp : r/2 ≤ p) (hδ : 0 ≤ δ) (hq : δ ≤ q) (hq' : q ≤ 2*r)
    {K C H : ℝ}
    (hR : ‖second d.residualMap (d.graph (endData q δ z))‖ ≤ C*K + H)
    (hT : ‖second (Function.uncurry d.terminal) (d.graph (endData q δ z))‖ ≤ K)
    (hsmall : 16*r*(2304*C+36) ≤ 1) (hforce : 16*r*2304*H ≤ K) :
    ‖second (d.scaled p q δ) z‖ ≤ K := by
  apply (h.second_scaled_estimate hs hr hp hδ hq hq' hR hT).trans
  have hk : 0 ≤ K := le_trans (by positivity) hT
  linarith only [hforce,mul_le_mul_of_nonneg_right hsmall hk]

namespace Certified

open Tuning
variable {ϱ ε : ℝ} {D : Scalar} {P : Passages}

/-- The local certificate used in the scalar recursion already provides
all the regularity assumptions at the solved central chain. -/
theorem regular_central (h : d.Certified r ϱ ε D P x) (hx : x ∈ intervals r) :
    d.Regular (central S U r x) := by
  obtain ⟨hs,hd,_⟩ := h.solve hx
  let w := d.solution (central S U r x) - track S U r D P x
  have hw : ‖w‖ ≤ 32 * ε := by simpa only [dist_eq_norm] using hd
  have hh := h.regular w hw
  have he : track S U r D P x + w = d.solution (central S U r x) := add_sub_cancel _ _
  dsimp only at hh
  rw [he] at hh
  exact ⟨hs,hh.1,hh.2.1,hh.2.2⟩

theorem second_next (h : d.Certified r ϱ ε D P x) (hx : x ∈ intervals r) :
    |deriv (deriv (d.next r)) x| ≤ r * d.curvature (central S U r x) :=
  h.bounds.second_next (h.regular_central hx) h.round.small.rpos

/-- A residual Hessian of order r propagates the order r² bound
for the scalar tuning displacement. -/
theorem second_tuning (h : d.Certified r ϱ ε D P x) (hx : x ∈ intervals r)
    {C K : ℝ} (hK : 0 ≤ K) (hC : 4608*C ≤ K) (hr : 72*r ≤ 1)
    (hR : ‖second d.residualMap (d.graph (central S U r x))‖ ≤ C*r)
    (hT : ‖second (Function.uncurry d.terminal) (d.graph (central S U r x))‖ ≤ K*r^2) :
    |deriv (deriv (d.next r)) x| ≤ K*r^2 := by
  have hp := h.round.small.rpos
  apply (h.second_next hx).trans
  have hc : d.curvature (central S U r x) ≤ 2304*(C*r)+36*(K*r^2) :=
    add_le_add (mul_le_mul_of_nonneg_left hR (by norm_num))
      (mul_le_mul_of_nonneg_left hT (by norm_num))
  apply (mul_le_mul_of_nonneg_left hc hp.le).trans
  linarith only [mul_le_mul_of_nonneg_right hC (sq_nonneg r),
    mul_le_mul_of_nonneg_right hr (show 0 ≤ K*r^2 by positivity)]

end Certified

#print axioms Certified.second_tuning
#print axioms Bounds.second_scaled_propagate
#print axioms Bounds.second_scaled
#print axioms Bounds.second_next
end Data
end Closing.LinkRound
