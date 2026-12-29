module

public import ClosingVerification.PerturbArcNormal

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Uniform slope and curvature estimates for the comparison maps. -/
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace Closing.PerturbArc
open Angular Fold.Nominal DigitsReal
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {Δ s U V C τ x K H : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {a : Arc d i j} {E J : ℝ → ℝ} {z : Direction} {φ : Switch.Params}

theorem first_low (s U V : ℝ)
    (he : DifferentiableAt ℝ E x) (hj : DifferentiableAt ℝ J x)
    (hh : DifferentiableAt ℝ a.h (E x)) :
    HasDerivAt (low a s U V E J)
      (1 + (1-s^4)/width i.succ * (deriv a.h (E x) * deriv E x) + s^5*deriv J x) x :=
  (((hasDerivAt_id' x).add_const _).add ((hh.hasDerivAt.comp x he.hasDerivAt).const_mul _)).add
    (hj.hasDerivAt.const_mul _)

theorem second_low (s U V : ℝ)
    (he : ContDiffAt ℝ 2 E x) (hj : ContDiffAt ℝ 2 J x)
    (hh : ContDiffAt ℝ 2 a.h (E x)) :
    HasDerivAt (deriv (low a s U V E J))
      ((1-s^4)/width i.succ *
        (deriv (deriv a.h) (E x) * deriv E x * deriv E x + deriv a.h (E x) * deriv (deriv E) x) +
        s^5*deriv (deriv J) x) x := by
  have hE := (he.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hJ := (hj.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hH := (hh.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := (((hH.hasDerivAt.comp x (he.differentiableAt (by norm_num)).hasDerivAt).mul
    hE.hasDerivAt).const_mul ((1-s^4)/width i.succ)).const_add 1
  apply (h.add (hJ.hasDerivAt.const_mul (s^5))).congr_of_eventuallyEq
  filter_upwards [he.eventually (by decide),hj.eventually (by decide),
    he.continuousAt.eventually (hh.eventually (by decide))] with w hw hw' hh'
  exact (first_low s U V (hw.differentiableAt (by norm_num)) (hw'.differentiableAt (by norm_num))
    (hh'.differentiableAt (by norm_num))).deriv

structure Contact (a : Arc d i j) (K x : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 a.h x
  value : |a.h x| ≤ K * |x|^4
  first : |deriv a.h x| ≤ K * |x|^3
  second : |deriv (deriv a.h) x| ≤ K * |x|^2

theorem contact_bounds (A : Arcs d) :
    ∃ t K : ℝ, 0 < t ∧ 1 ≤ K ∧ ∀ x, |x| ≤ t → ∀ i j, Contact (A i j) K x := by
  obtain ⟨K,hK,h⟩ := common_bounds A
  have he : ∀ᶠ w in 𝓝 (0:ℝ), ∀ i j, ContDiffAt ℝ 2 (A i j).h w :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((A i j).smooth_zero.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by decide)
  obtain ⟨t,ht,hh⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (he.and h)
  refine ⟨t,max K 1,ht,le_max_right _ _,fun w hw i j => ?_⟩
  obtain ⟨hu,hv⟩ := hh (show w ∈ Metric.closedBall 0 t by
    simpa [Metric.mem_closedBall,Real.norm_eq_abs] using hw)
  exact ⟨hu i j,(hv i j).height.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    (hv i j).slope.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    (hv i j).curve.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

structure Estimates (f : ℝ → ℝ) (x s C K r : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  value : |f x-x| ≤ 2*s + K*r^4 + s^5*C
  slope : |deriv f x-1| ≤ K*r^3*C + s^5*C
  curve : |deriv (deriv f) x| ≤ K*r^2*C*C + K*r^3*C + s^5*C

theorem Normal.estimate (n : Normal a s U V C τ z φ E J) (hs : 0 < s) (hs' : s ≤ 1)
    (hc : 1 ≤ C) (hk : 1 ≤ K) (hu : |U| ≤ 1) (hv : |V| ≤ 1)
    (hx : |x-digit j| ≤ τ) (hh : Contact a K (E x)) {r : ℝ} (hr : |E x| ≤ r) :
    Estimates (low a s U V E J) x s C K r := by
  have hC : 0 ≤ C := by linarith
  have hK : 0 ≤ K := by linarith
  have hR : 0 ≤ r := (abs_nonneg _).trans hr
  have he := n.position x hx
  have hj := n.shift x hx
  have hs₄ : s^4 ≤ 1 := pow_le_one₀ hs.le hs'
  have hw : |(1-s^4)/width i.succ| ≤ 1 := unit_div _ (by
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-s^4)]
    linarith [pow_nonneg hs.le 4])
  have hr₄ := hh.value.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hr 4) hK)
  have hr₃ := hh.first.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hr 3) hK)
  have hr₂ := hh.second.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hr 2) hK)
  have hsmall (v : ℝ) (h : |v| ≤ C) : |s^5*v| ≤ s^5*C := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < s^5)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hfactor (v B : ℝ) (h : |v| ≤ B) : |(1-s^4)/width i.succ*v| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg v) hw).trans h
  refine ⟨?_,?_,?_,?_⟩
  · have h := hh.smooth.comp x he.smooth
    exact ((contDiffAt_id.add contDiffAt_const).add
      (contDiffAt_const.mul h)).add (contDiffAt_const.mul hj.smooth)
  · unfold low out
    rw [show x + s*(V/width i.succ-U/width i.castSucc) + (1-s^4)/width i.succ*a.h (E x) +
      s^5*J x - x = s*(V/width i.succ-U/width i.castSucc) + (1-s^4)/width i.succ*a.h (E x) +
      s^5*J x by ring]
    apply (abs_add_le _ _).trans
    refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ (hfactor _ _ hr₄))) (hsmall _ hj.value)
    rw [abs_mul,abs_of_pos hs,mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ hs.le
    exact (abs_sub _ _).trans (by linarith [unit_div i.succ hv,unit_div i.castSucc hu])
  · rw [(first_low s U V (he.smooth.differentiableAt (by norm_num))
       (hj.smooth.differentiableAt (by norm_num)) (hh.smooth.differentiableAt (by norm_num))).deriv,
       add_assoc,add_sub_cancel_left]
    refine (abs_add_le _ _).trans (add_le_add (hfactor _ _ ?_) (hsmall _ hj.slope))
    rw [abs_mul]
    exact mul_le_mul hr₃ he.slope (abs_nonneg _) (by positivity)
  · rw [(second_low s U V he.smooth hj.smooth hh.smooth).deriv]
    refine (abs_add_le _ _).trans (add_le_add (hfactor _ _ ?_) (hsmall _ hj.curve))
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (mul_le_mul hr₂ he.slope (abs_nonneg _) (by positivity))
      he.slope (abs_nonneg _) (by positivity)) (mul_le_mul hr₃ he.curve (abs_nonneg _) (by positivity))

theorem Normal.argument (n : Normal a s U V C τ z φ E J)
    (hs : 0 < s) (hs' : s ≤ 1) (hc : 1 ≤ C) (hu : |U| ≤ 1)
    (hx : |x-digit j| ≤ τ) :
    |E x| ≤ |x-digit j| + (1+C)*s := by
  have hh : |s*U/width i.castSucc| ≤ s := by
    rw [mul_div_assoc,abs_mul,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le (unit_div _ hu)
  have hp : s^4 ≤ s := by
    simpa using pow_le_pow_of_le_one hs.le hs' (by decide : (1:ℕ) ≤ 4)
  have ht := (n.location x hx).trans (mul_le_mul_of_nonneg_left hp (by linarith))
  have h := abs_sub (x-digit j) (s*U/width i.castSucc)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h,abs_le.mp ht]

theorem Estimates.tight {f : ℝ → ℝ} {D : ℝ}
    (h : Estimates f x s C K (D*s)) (hc : 1 ≤ C) (hk : 1 ≤ K)
    (hs : 0 < s) (hs' : s ≤ 1) (hd : 0 ≤ D)
    (hv : K*D^4*s^3 + s^4*C ≤ 1) :
    |f x-x| ≤ 3*s ∧ |deriv f x-1| ≤ (K*D^2*C*C + K*D^3*C + C)*s^3 ∧
    |deriv (deriv f) x| ≤ (K*D^2*C*C + K*D^3*C + C)*s^2 := by
  have hC : 0 ≤ C := by linarith
  have hK : 0 ≤ K := by linarith
  have h53 : s^5 ≤ s^3 := pow_le_pow_of_le_one hs.le hs' (by decide)
  have h32 : s^3 ≤ s^2 := pow_le_pow_of_le_one hs.le hs' (by decide)
  refine ⟨h.value.trans ?_,h.slope.trans ?_,h.curve.trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hv hs.le]
  · linarith only [mul_le_mul_of_nonneg_right h53 hC,
      show 0 ≤ K*D^2*C*C*s^3 by positivity]
  · linarith only [mul_le_mul_of_nonneg_right (h53.trans h32) hC,
      mul_le_mul_of_nonneg_left h32 (show 0 ≤ K*D^3*C by positivity)]

def family (A : Arcs d) (s U V : ℝ) (E J : Fold.Perturb.Arcs) : Fold.Perturb.Arcs :=
  fun i j => low (A i j) s U V (E i j) (J i j)

theorem uniform_low (A : Arcs d) :
    ∃ τ C : ℝ, 0 < τ ∧ 1 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∃ B : ℝ, 1 ≤ B ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ (z : Direction) (φ : Switch.Params) (U V : ℝ),
      ‖φ‖ ≤ 1 → |U| ≤ 1 → |V| ≤ 1 → ∃ E J : Fold.Perturb.Arcs,
      (∀ i j, Normal (A i j) s U V C τ z φ (E i j) (J i j)) ∧
      Fold.Perturb.Low s τ 3 H B (family A s U V E J) := by
  obtain ⟨t,C,ht,hc,hb⟩ := common_box A 1
  obtain ⟨u,K,hu,hk,hh⟩ := contact_bounds A
  have hC : 0 ≤ C := by linarith
  have hK : 0 ≤ K := by linarith
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have tiny {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (h : f 0 < b) :
      ∀ᶠ s : ℝ in 𝓝[>] 0, f s ≤ b :=
    ((hf.tendsto 0).eventually (eventually_le_nhds h)).filter_mono nhdsWithin_le_nhds
  have hτ : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ≤ t/2 ∧ 2*τ ≤ u ∧ K*(2*τ)^3*C ≤ 1/40 := by
    exact (tiny (f := id) continuous_id (by change (0:ℝ) < t/2; positivity)).and
      ((tiny (f := fun τ => 2*τ) (by fun_prop) (by simpa using hu)).and
        (tiny (f := fun τ => K*(2*τ)^3*C) (by fun_prop) (by norm_num)))
  obtain ⟨τ,hτ₀,hτ₁,hτ₂,hτ₃⟩ := (hp.and hτ).exists
  refine ⟨τ,C,hτ₀,hc,fun H hH => ?_⟩
  let D := H+1+C
  have hD : 0 ≤ D := by unfold D; linarith
  refine ⟨K*D^2*C*C + K*D^3*C + C,by
    linarith [show 0 ≤ K*D^2*C*C by positivity,show 0 ≤ K*D^3*C by positivity],?_⟩
  have h₁ : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 := tiny (f := id) continuous_id zero_lt_one
  have h₂ : ∀ᶠ s : ℝ in 𝓝[>] 0, (1+C)*s ≤ τ := tiny (by fun_prop) (by simpa using hτ₀)
  have h₃ : ∀ᶠ s : ℝ in 𝓝[>] 0, H*s ≤ τ := tiny (by fun_prop) (by simpa using hτ₀)
  have h₄ : ∀ᶠ s : ℝ in 𝓝[>] 0, s^5*C ≤ 1/40 := tiny (by fun_prop) (by norm_num)
  have h₅ : ∀ᶠ s : ℝ in 𝓝[>] 0, K*D^4*s^3 + s^4*C ≤ 1 := tiny (by fun_prop) (by norm_num)
  filter_upwards [hp,h₁,h₂,h₃,h₄,h₅] with s hs hs' ht₁ ht₂ ht₃ ht₄
  intro z φ U V hφ hU hV
  have hs₂ : s ≤ t/2 := by linarith [mul_nonneg hC hs.le]
  choose E J h using fun i j => of_box (A i j) (hb i j z φ hφ) ht hc hs hs₂ hU V
  have loc (i : Fin 3) (j : Fin 4) (w : ℝ) (hw : |w-digit j| ≤ τ) :
      |E i j w| ≤ |w-digit j| + (1+C)*s ∧ |E i j w| ≤ 2*τ ∧ Contact (A i j) K (E i j w) := by
    have ha := (h i j).argument hs hs' hc hU (hw.trans hτ₁)
    have hw' : |E i j w| ≤ 2*τ := by linarith
    exact ⟨ha,hw',hh _ (hw'.trans hτ₂) i j⟩
  refine ⟨E,J,fun i j => ?_,?_,?_⟩
  · exact ⟨fun w hw => (h i j).position _ (hw.trans hτ₁),
      fun w hw => (h i j).shift _ (hw.trans hτ₁),
      fun w hw => (h i j).location _ (hw.trans hτ₁),
      fun w hw => (h i j).variation _ (hw.trans hτ₁),
      fun w hw => (h i j).read _ (hw.trans hτ₁)⟩
  · intro i j w hw
    obtain ⟨_,ha,hq⟩ := loc i j w hw
    have hm := (h i j).estimate hs hs' hc hk hU hV (hw.trans hτ₁) hq ha
    refine ⟨hm.smooth,?_⟩
    change |deriv (low (A i j) s U V (E i j) (J i j)) w| ≤ _
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hm.slope]
  · intro i j w hw
    obtain ⟨ha,_,hq⟩ := loc i j w (hw.trans ht₂)
    have hl : |E i j w| ≤ D*s := by unfold D; linarith
    exact ((h i j).estimate hs hs' hc hk hU hV (hw.trans (ht₂.trans hτ₁)) hq hl).tight
      hc hk hs hs' hD ht₄

#print axioms uniform_low
end Closing.PerturbArc

