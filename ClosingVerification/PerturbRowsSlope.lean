module

public import ClosingVerification.PerturbRowsChain

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! First derivatives at the new level. The hypothesis on the product
is for the four old center derivatives. We compare that product with
the actual derivative along the interval-coordinate comparison curve,
then transfer the bound by a one-sided secant. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox DigitsReal
set_option maxHeartbeats 1600000
variable {r s τ C H B p q t η ε K M a μ : ℝ} {i : Fin 3} {j k : Fin 4}
  {f : Perturb.Arcs} {c : Cells} {z : Ends} {x : ℝ}

def weight (c : Cells) (r : ℝ) (k : Fin 4) :=
  deriv (c.scalar k) (Tuning.center r k)

def product (c : Cells) (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => if hn : n < 4 then weight c r ⟨n,hn⟩ * product c r n else 0

def cost : ℕ → ℝ
  | 0 => 1
  | n+1 => 4*cost n + 64

structure Slope (c : Cells) (r s p q B K μ : ℝ) : Prop where
  pos : 0 < μ
  small : μ ≤ 1/60000
  old : ∀ k, Matched.Trace (c.F k) r (1/10) k
  centerProduct : |Perturb.product c r 4 - 1| ≤ μ
  start : |q/r-1| ≤ μ
  finish : |r/p-1| ≤ μ
  arc : B*s^3 ≤ μ
  loss : 2*K*r^3 ≤ μ

theorem Slope.center (u : Slope c r s p q B K μ) (hr : 0 < r) (k : Fin 4) :
    |weight c r k| ≤ 2 := by
  have hy : |weight c r k-1| ≤ 1/10 := u.old k _ (box_base hr k).1
  rw [abs_le] at hy ⊢
  constructor <;> linarith

theorem Slope.products (u : Slope c r s p q B K μ) (hr : 0 < r)
    (n : ℕ) (hn : n ≤ 4) : |product c r n| ≤ 2^n := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product,dite_eq_left (show n < 4 by omega),abs_mul,pow_succ']
    exact mul_le_mul (u.center hr _) (ih (by omega)) (abs_nonneg _) (by norm_num)

private theorem mult_step {a b l u v e : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hv : |v| ≤ 16)
    (hl : |l| ≤ 2) (hab : |a-b| ≤ μ) (hl' : |l-1| ≤ μ) (hu : |u-v| ≤ e*μ) :
    |l*(a*u)-b*v| ≤ (4*e+64)*μ := by
  have hμ := (abs_nonneg _).trans hab
  have h₁ : |l*a*(u-v)| ≤ 4*(e*μ) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul ((mul_le_mul hl ha (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
      hu (abs_nonneg _) (by norm_num)
  have h₂ : |l*(a-b)*v| ≤ 2*μ*16 := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hl hab (abs_nonneg _) (by norm_num)) hv
      (abs_nonneg _) (by positivity)
  have h₃ : |(l-1)*b*v| ≤ μ*2*16 := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hl' hb (abs_nonneg _) hμ) hv (abs_nonneg _) (by positivity)
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]

namespace Source
variable (h : Source c r p q t η ε K M s τ C H B f j)
include h

theorem scalar_smooth {y : ℝ} (hy : |y-Tuning.center r k| ≤ RoundBox.radius r k) :
    ContDiffAt ℝ 2 (c.scalar k) y ∧ ‖second (c.scalar k) y‖ ≤ K*r^2 := by
  let L := ContinuousLinearMap.inl ℝ ℝ (Left × Right)
  have hl : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖(v,(0 : Left × Right))‖ ≤ _
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),one_mul]
  have hx : L y ∈ bset r k := ⟨hy,show ‖(0:Left × Right)‖ ≤ 1 by simp⟩
  have ha := ((h.old k).smooth _ hx).1
  exact ⟨ha.comp y L.contDiff.contDiffAt,(second_pre_linear L hl ha).trans
    ((h.old k).second _ hx).1⟩

theorem scalar_slope (u : Slope c r s p q B K μ) (hz : z ∈ bset r j) (k : Fin 4) :
    let x := path c r q f j z.1 k
    let F := c.scalar k
    DifferentiableAt ℝ F x ∧ |deriv F x| ≤ 2 ∧ |deriv F x-weight c r k| ≤ μ := by
  let x := path c r q f j z.1 k
  let a := Tuning.center r k
  let S := Metric.closedBall a (RoundBox.radius r k)
  have hr := h.cfg.pos
  have hx : |x-a| ≤ RoundBox.radius r k :=
    (h.scalar_center hz k).trans (mul_le_mul_of_nonneg_left (by norm_num : (3:ℝ)/2 ≤ 21/10)
      (mul_pos hr (DigitsReal.width_pos k)).le)
  have hs (y : ℝ) (hy : y ∈ S) := h.scalar_smooth (k := k) (y := y)
    (by simpa [S,a,Metric.mem_closedBall,Real.dist_eq] using hy)
  have ha : a ∈ S := Metric.mem_closedBall_self ((abs_nonneg _).trans hx)
  have hm : x ∈ S := by simpa [S,Metric.mem_closedBall,Real.dist_eq] using hx
  have hf (y : ℝ) (hy : y ∈ S) : DifferentiableAt ℝ (fderiv ℝ (c.scalar k)) y :=
    ((hs y hy).1.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hd := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le hf
    (fun y hy => (hs y hy).2) ha hm
  have hw : ‖x-a‖ ≤ 2*r := by
    rw [Real.norm_eq_abs]
    exact (h.scalar_center hz k).trans (by
      linarith only [mul_le_mul_of_nonneg_left (Tuning.width_bounds k).2 hr.le,hr])
  have hk : 0 ≤ K*r^2 := (norm_nonneg (second (c.scalar k) _)).trans (hs x hm).2
  have ht := (fderiv ℝ (c.scalar k) x - fderiv ℝ (c.scalar k) a).le_opNorm (1:ℝ)
  rw [norm_one,mul_one] at ht
  have hb : |deriv (c.scalar k) x-1| ≤ 1/10 := u.old k _ hx
  refine ⟨(hs x hm).1.differentiableAt (by decide),?_,?_⟩
  · change |deriv (c.scalar k) x| ≤ 2
    rw [abs_le] at hb ⊢
    constructor <;> linarith
  · rw [← Real.norm_eq_abs]
    exact ht.trans (hd.trans ((mul_le_mul_of_nonneg_left hw hk).trans
      (by linarith only [u.loss])))

theorem lift_slope (u : Slope c r s p q B K μ) (hz : z ∈ bset r j) (k : Fin 4) :
    let y := run c r q f j z.1 k.val
    HasDerivAt (fun x => x+shift c r k x) (deriv (c.scalar k) (path c r q f j z.1 k)) y := by
  let y := run c r q f j z.1 k.val
  let F := c.scalar k
  have he : DifferentiableAt ℝ F (Tuning.chart r k y) := (h.scalar_slope u hz k).1
  have ht := (Tuning.chart_deriv r k y)
  have hw := he.hasDerivAt.comp y ht
  have hv := (hasDerivAt_id' y).add ((hw.sub ht).div_const (r*width k))
  have hr := h.cfg.pos
  have h₀ := DigitsReal.width_pos k
  have ha : 1+(deriv F (Tuning.chart r k y)*(r*width k)-r*width k)/(r*width k) =
      deriv F (Tuning.chart r k y) := by field_simp;ring
  rw [ha] at hv
  exact hv

theorem derivative (u : Slope c r s p q B K μ) (hz : z ∈ bset r j)
    (n : ℕ) (hn : n ≤ 3) :
    ∃ d, HasDerivAt (fun x => run c r q f j x n) d z.1 ∧
      |d-product c r n| ≤ cost n*μ := by
  have hr := h.cfg.pos
  induction n with
  | zero =>
    refine ⟨q/r,?_,?_⟩
    · simpa only [run,mul_one] using! (hasDerivAt_id' z.1).const_mul (q/r)
    · simpa [product,cost] using u.start
  | succ n ih =>
    obtain ⟨d,hd,he⟩ := ih (by omega)
    let i : Fin 3 := ⟨n,by omega⟩
    let k := i.castSucc
    let v := run c r q f j z.1 n
    let g := fun x => x+shift c r k x
    have hx : |g v-digit j| < H*s := by
      have hh := h.transfer_margin hz i (y := c.scalar k (path c r q f j z.1 k)) (by
        rw [dist_self]
        linarith [h.span_pos,h.cfg.fast_nonneg])
      rw [h.before] at hh
      exact hh
    obtain ⟨hf,hf'⟩ := h.low.wide i j _ (hx.le.trans h.region.wide)
    have ht := h.low.tight i j _ hx.le
    have h₁ := (h.lift_slope u hz k).comp z.1 hd
    have h₂ := (hf.differentiableAt (by decide)).hasDerivAt.comp z.1 h₁
    have hm := h.scalar_slope u hz k
    have hp : |product c r n| ≤ 16 := (u.products hr n (by omega)).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : n ≤ 4)).trans_eq (by norm_num))
    refine ⟨deriv (f i j) (g v) * (deriv (c.scalar k) (path c r q f j z.1 k) * d),?_,?_⟩
    · have hrun : (fun x => run c r q f j x (n+1)) =
          f i j ∘ g ∘ fun x => run c r q f j x n := by
        funext x
        rw [run,dite_eq_left (show n < 3 by omega)]; rfl
      rw [hrun]
      exact h₂
    · rw [cost,product,dite_eq_left (show n < 4 by omega)]
      exact mult_step hm.2.1 (u.center hr k) hp (hf'.trans (by norm_num))
        hm.2.2 (ht.2.1.trans u.arc) he

theorem predicted_slope (u : Slope c r s p q B K μ) (hz : z ∈ bset r j) :
    DifferentiableAt ℝ (predicted c r p q f j) z.1 ∧
      |deriv (predicted c r p q f j) z.1-1| ≤ 5999*μ := by
  obtain ⟨d,hd,he⟩ := h.derivative u hz 3 le_rfl
  have ht := (Tuning.chart_deriv r 3 _).comp z.1 hd
  have hm := h.scalar_slope u hz 3
  have hf := hm.1.hasDerivAt.comp z.1 ht
  have hv := (normalize_deriv p _).comp z.1 hf
  have hu : |product c r 3| ≤ 16 := (u.products h.cfg.pos 3 (by decide)).trans (by norm_num)
  have hw : |r/p| ≤ 2 := by
    have hh := u.finish
    rw [abs_le] at hh ⊢
    constructor <;> linarith [u.small]
  have ha := mult_step hm.2.1 (u.center h.cfg.pos 3) hu hw hm.2.2 u.finish he
  have he' : 1/p*(deriv (c.scalar 3) (path c r q f j z.1 3)*(r*width 3*d)) =
      r/p*(deriv (c.scalar 3) (path c r q f j z.1 3)*d) := by
    norm_num [width]
    ring
  change HasDerivAt (predicted c r p q f j)
    (1/p*(deriv (c.scalar 3) (path c r q f j z.1 3)*(r*width 3*d))) z.1 at hv
  rw [he'] at hv
  refine ⟨hv.differentiableAt,?_⟩
  rw [hv.deriv]
  have hh := u.centerProduct
  rw [product,dite_eq_left (by decide : 3 < 4)] at hh
  change |weight c r 3 * product c r 3 - 1| ≤ μ at hh
  norm_num only [cost] at ha
  rw [abs_le] at ha hh ⊢
  constructor <;> linarith [u.pos]
end Source

#print axioms Source.predicted_slope

private theorem secant {F G : ℝ → ℝ} {I : Set ℝ} {L : ℝ} {x y : ℝ}
    (hc : Convex ℝ I) (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) (hr : y-x = r)
    (hF : ∀ z ∈ I, DifferentiableAt ℝ F z ∧ DifferentiableAt ℝ (deriv F) z ∧
      |deriv (deriv F) z| ≤ L)
    (hG : ∀ z ∈ I, DifferentiableAt ℝ G z ∧ |deriv G z-1| ≤ 5999*μ)
    (h : ∀ z ∈ I, |F z-G z| ≤ μ*r/2)
    (hL : L*r ≤ μ) :
    |deriv F x-1| ≤ 6001*μ ∧ |deriv F y-1| ≤ 6001*μ := by
  have hm : Icc x y ⊆ I := hc.ordConnected.out hx hy
  have hf : DifferentiableOn ℝ F (Icc x y) := fun z hz => (hF z (hm hz)).1.differentiableWithinAt
  have hg : DifferentiableOn ℝ G (Icc x y) := fun z hz => (hG z (hm hz)).1.differentiableWithinAt
  obtain ⟨a,ha,he⟩ := exists_deriv_eq_slope F hxy hf.continuousOn (hf.mono Ioo_subset_Icc_self)
  obtain ⟨b,hb,hu⟩ := exists_deriv_eq_slope G hxy hg.continuousOn (hg.mono Ioo_subset_Icc_self)
  have hp : 0 < r := by linarith
  have h₁ : |deriv F a-deriv G b| ≤ μ := by
    rw [he,hu,← sub_div,hr,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    have h₀ := h x hx
    have h₂ := h y hy
    rw [abs_le] at h₀ h₂ ⊢
    constructor <;> linarith
  have h₂ := (hG b (hm (Ioo_subset_Icc_self hb))).2
  have hd (z : ℝ) (hz : z ∈ Icc x y) : |deriv F z-deriv F a| ≤ μ := by
    have hv := hc.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hF t ht).2.1)
      (fun t ht => by rw [Real.norm_eq_abs]; exact (hF t ht).2.2)
      (hm (Ioo_subset_Icc_self ha)) (hm hz)
    have hv' : ‖z-a‖ ≤ r := by
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [ha.1,ha.2,hz.1,hz.2]
    rw [← Real.norm_eq_abs]
    exact hv.trans ((mul_le_mul_of_nonneg_left hv'
      ((abs_nonneg _).trans (hF x hx).2.2)).trans hL)
  have h₃ := hd x (left_mem_Icc.mpr hxy.le)
  have h₄ := hd y (right_mem_Icc.mpr hxy.le)
  simp only [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> constructor <;> linarith only [h₁,h₂,h₃,h₄]

namespace Source
variable (h : Source c r p q t η ε K M s τ C H B f j)
include h

theorem fresh_slope (u : Slope c r s p q B K μ) (he : (64*ε+81*η)/p ≤ μ*r/2) :
    Matched.Trace (c.scaled p q t) r (6001*μ) j := by
  let I := Metric.closedBall (Tuning.center r j) (RoundBox.radius r j)
  let F := slice (c.scaled p q t) 0
  let G := predicted c r p q f j
  have hm (x : ℝ) (hx : x ∈ I) : (x,0,0) ∈ bset r j :=
    ⟨by simpa [I,Metric.mem_closedBall,Real.dist_eq] using hx,by simp⟩
  have hF (x : ℝ) (hx : x ∈ I) : DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ (deriv F) x ∧
      |deriv (deriv F) x| ≤ K*r^2 := by
    let L := ContinuousLinearMap.inl ℝ ℝ (Left × Right)
    have hl : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      change ‖(v,(0 : Left × Right))‖ ≤ _
      rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),one_mul]
    obtain ⟨hs,hk⟩ := h.matched.scalar_jet (hm x hx)
    have ha : ContDiffAt ℝ 2 (c.scaled p q t) (L x) := hs
    have hb : ContDiffAt ℝ 2 F x := ha.comp x L.contDiff.contDiffAt
    have hc : ‖second F x‖ ≤ K*r^2 := (second_pre_linear L hl ha).trans hk
    have hh := (hb.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have hd := hh.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x)
    refine ⟨hb.differentiableAt (by decide),hd.differentiableAt,?_⟩
    have hzero : deriv (deriv F) x = second F x 1 1 := by
      change fderiv ℝ (fun y => fderiv ℝ F y 1) x 1 = _
      rw [hd.fderiv]
      simp [second]
    rw [hzero,← Real.norm_eq_abs]
    exact (norm_second F x 1 1).trans (by simpa only [norm_one,mul_one] using! hc)
  have hG (x : ℝ) (hx : x ∈ I) : DifferentiableAt ℝ G x ∧ |deriv G x-1| ≤ 5999*μ :=
    h.predicted_slope u (hm x hx)
  have ht (x : ℝ) (hx : x ∈ I) : |F x-G x| ≤ μ*r/2 :=
    (h.solve (hm x hx)).2.2.trans he
  have hr := h.cfg.pos
  have hl : K*r^2*r ≤ μ := by linarith only [u.loss,u.pos]
  have hh : r ≤ RoundBox.radius r j := by
    unfold RoundBox.radius
    linarith only [mul_le_mul_of_nonneg_left (Tuning.width_bounds j).1 hr.le,hr]
  intro x hx
  have hx' : x ∈ I := by simpa [I,Metric.mem_closedBall,Real.dist_eq] using hx
  rw [abs_le] at hx
  by_cases h₀ : x ≤ Tuning.center r j
  · have hy : x+r ∈ I := by
      unfold I
      rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
      constructor <;> linarith
    exact (secant (convex_closedBall _ _) hx' hy (by linarith) (by ring) hF hG ht hl).1
  · have hy : x-r ∈ I := by
      unfold I
      rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
      constructor <;> linarith
    exact (secant (convex_closedBall _ _) hy hx' (by linarith) (by ring) hF hG ht hl).2

end Source

#print axioms Source.fresh_slope

end Closing.Fold.Perturb

