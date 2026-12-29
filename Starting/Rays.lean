module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Starting.Contact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
/-! A direct parametrization of the punctured reduced oval by rays in the (t,H)-plane. -/
open Filter Topology
open scoped ContDiff
noncomputable section
namespace Starting.Oval
open Quadrics

def P (a b e f r : ℝ) := r * ((r * a + b)^2 + e) - f

theorem positive_root {a b f : ℝ} (ha : 0 < a) (hb : 0 < b) (hf : 0 < f) (e : ℝ) :
    ∃! r, 0 < r ∧ P a b e f r = 0 := by
  let R := 1 + (1 + |e| + f) / a
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hbig : 1 + |e| + f ≤ R*a+b := by
    unfold R
    rw [add_mul, div_mul_cancel₀ _ ha.ne']
    linarith
  have hsq : f ≤ (R*a+b)^2+e := by nlinarith [sq_nonneg (R*a+b-1), neg_le_abs e, abs_nonneg e]
  have hPR : 0 ≤ P a b e f R := sub_nonneg.mpr
    (hsq.trans (le_mul_of_one_le_left (hf.le.trans hsq) hR))
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc (show 0 ≤ R by linarith)
    (show ContinuousOn (P a b e f) _ by unfold P; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (P a b e f 0) (P a b e f R) from
      ⟨by simp [P, hf.le], hPR⟩)
  have hp := lt_of_le_of_ne hr.1 (by rintro rfl; simp [P, hf.ne'] at hr')
  have mono : ∀ x y : ℝ, 0 < x → x < y → P a b e f x = 0 → P a b e f y ≠ 0 := by
    intro x y hx hxy hpx hpy
    have hc : 0 < (x*a+b)^2 + e := pos_of_mul_pos_right
      (show 0 < x * ((x*a+b)^2 + e) by rw [sub_eq_zero.mp hpx]; exact hf) hx.le
    have hlt : (x*a+b)^2 + e < (y*a+b)^2 + e :=
      add_lt_add_left (pow_lt_pow_left₀ (by linarith [mul_lt_mul_of_pos_right hxy ha])
        (by positivity) (by decide)) _
    have hm := mul_lt_mul hxy hlt.le hc (hx.trans hxy).le
    rw [sub_eq_zero.mp hpx, sub_eq_zero.mp hpy] at hm
    exact lt_irrefl _ hm
  refine ⟨r, ⟨hp,hr'⟩, ?_⟩
  rintro s ⟨hs,hs'⟩
  exact le_antisymm (le_of_not_gt (fun h => mono r s hp h hr' hs'))
    (le_of_not_gt (fun h => mono s r hs h hs' hr'))

theorem root_simple {a b e f r : ℝ} (ha : 0 < a) (hb : 0 < b) (hf : 0 < f)
    (hr : 0 < r) (he : P a b e f r = 0) :
    ∃ k : ℝ, 0 < k ∧ HasDerivAt (P a b e f) k r := by
  have hc : 0 < (r*a+b)^2 + e := pos_of_mul_pos_right
    (show 0 < r * ((r*a+b)^2 + e) by rw [sub_eq_zero.mp he]; exact hf) hr.le
  have h := hasDerivAt_id' r
  have hd := (h.mul (((((h.mul_const a).add_const b).pow 2).add_const e))).sub_const f
  refine ⟨_, ?_, hd⟩
  dsimp
  positivity

def curve (d : Kind) (C τ : ℝ) (y : ℝ × ℝ) :=
  reduced d C τ (A₁ d C y.1 y.2) (A₂ d C y.1 y.2)

def a (d : Kind) (C x : ℝ) := α d*x^2 + C*(μ d*x + ν d*C)
def b (d : Kind) (C : ℝ) := δ d*C^2
def e (d : Kind) (C τ x : ℝ) := τ*(1+C^2)^2*C*(η d*x + χ d*C)
def f (d : Kind) (C τ : ℝ) := τ*(1+C^2)^2*σ d*C^2

theorem coefficients (d : Kind) {C τ : ℝ} (hc : Center C) (hτ : 0 < τ) (x : ℝ) :
    0 < a d C x ∧ 0 < b d C ∧ 0 < f d C τ := by
  have hc2 := sq_pos_of_ne_zero (simple_center hc).1
  obtain ⟨_, hs, hδ⟩ := parameter_signs (R := ℝ) d
  refine ⟨?_, mul_pos hδ hc2, mul_pos (mul_pos (by positivity) hs) hc2⟩
  have hsquare := sq_nonneg (x + (μ d : ℝ) / (2*α d) * C)
  cases d <;> norm_num [a, α, g, r₁, r₂, μ, ν] at hsquare ⊢ <;>
    nlinarith only [hc2, hsquare]

theorem ray_equation (d : Kind) (C τ x r : ℝ) :
    curve d C τ (r*x, r*C) = r*P (a d C x) (b d C) (e d C τ x) (f d C τ) r := by
  unfold curve reduced
  dsimp only
  rw [projected_g, projected_w]
  unfold K P a b e f
  ring

theorem ray_unique (d : Kind) {C τ : ℝ} (hc : Center C) (hτ : 0 < τ) (x : ℝ) :
    ∃! r : ℝ, 0 < r ∧ curve d C τ (r*x, r*C) = 0 := by
  obtain ⟨ha,hb,hf⟩ := coefficients d hc hτ x
  have h (r : ℝ) : (0 < r ∧ curve d C τ (r*x, r*C) = 0) ↔
      (0 < r ∧ P (a d C x) (b d C) (e d C τ x) (f d C τ) r = 0) := by
    rw [ray_equation]
    exact and_congr_right (fun hr => mul_eq_zero_iff_left hr.ne')
  simp_rw [h]
  exact positive_root ha hb hf _

#print axioms ray_unique
end Starting.Oval

namespace Starting.Oval
open Quadrics

theorem smooth_radius (d : Kind) {C τ : ℝ} (hc : Center C) (hτ : 0 < τ) :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ ∀ x, 0 < R x ∧
      curve d C τ (R x*x,R x*C) = 0 ∧
      ∃ k : ℝ, 0 < k ∧ HasDerivAt (fun r => curve d C τ (r*x,r*C)) k (R x) := by
  let F (p : ℝ × ℝ) := P (a d C p.1) (b d C) (e d C τ p.1) (f d C τ) p.2
  have hu (x : ℝ) : ∃! r, 0 < r ∧ F (x,r) = 0 := by
    obtain ⟨ha,hb,hf⟩ := coefficients d hc hτ x
    exact positive_root ha hb hf (e d C τ x)
  choose R hR using fun x => (hu x).exists
  have hd (x : ℝ) : ∃ k : ℝ, 0 < k ∧ HasDerivAt (fun r => F (x,r)) k (R x) := by
    obtain ⟨ha,hb,hf⟩ := coefficients d hc hτ x
    exact root_simple ha hb hf (hR x).1 (hR x).2
  refine ⟨R, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    obtain ⟨k, hk, hdx⟩ := hd x
    have hs : ContDiffAt ℝ ∞ F (x,R x) := by
      unfold F P a e
      fun_prop
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hinv : (fderiv ℝ F (x,R x) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
      have ht := (hs.differentiableAt hn).hasFDerivAt.comp (R x)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (R x))
      exact ⟨_, (hdx.hasFDerivAt_equiv hk.ne').unique ht⟩
    let g := hs.implicitFunction hn hinv
    have hg : g x = R x := hs.implicitFunction_apply_self hn hinv
    have hgs : ContDiffAt ℝ ∞ g x := hs.contDiffAt_implicitFunction hn hinv
    have he : ∀ᶠ y in 𝓝 x, F (y,g y) = F (x,R x) :=
      hs.eventually_apply_implicitFunction hn hinv
    apply hgs.congr_of_eventuallyEq
    filter_upwards [he, hgs.continuousAt.eventually (lt_mem_nhds
      (show 0 < g x by rw [hg]; exact (hR x).1))] with y hy hy'
    exact (hu y).unique (hR y) ⟨hy',hy.trans (hR x).2⟩
  · intro x
    obtain ⟨k, hk, hdx⟩ := hd x
    refine ⟨(hR x).1, ?_, 1 * F (x, R x) + R x * k, ?_, ?_⟩
    · rw [ray_equation]
      exact mul_eq_zero_of_right _ (hR x).2
    · exact (show 0 < 1 * F (x, R x) + R x * k by
        rw [(hR x).2, mul_zero, zero_add]
        exact mul_pos (hR x).1 hk)
    · simp_rw [ray_equation]
      exact (hasDerivAt_id' _).mul hdx

#print axioms smooth_radius
end Starting.Oval
