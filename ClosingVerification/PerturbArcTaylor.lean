module

public import ClosingVerification.PerturbArcSlope
public import ClosingVerification.StripStep

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The low-increment terms required by StripStep.Comparison. The
coefficient G includes the factor (1-s⁴) common to all four types. -/
noncomputable section
open Filter Set Topology
namespace Closing.PerturbArc
open Angular Fold.Nominal DigitsReal CarryImprovement
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000
variable {Δ s U V C τ x K H T M B W : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {a : Arc d i j} {E J : ℝ → ℝ} {z : Direction} {φ : Switch.Params}

def G (d : Switch.Data Δ) (s : ℝ) (i : Fin 3) :=
  (1-s^4) / width i.succ * gamma0 d.τ i

def increment (a : Arc d i j) (s : ℝ) (E J : ℝ → ℝ) (w : ℝ) :=
  (1-s^4)/width i.succ * a.h (E w) + s^5*J w

theorem low_eq_increment :
    low a s U V E J x = x + s*(V/width i.succ-U/width i.castSucc) + increment a s E J x := by
  unfold low out increment
  ring

theorem gamma_bounds (d : Switch.Data Δ) :
    ∀ᶠ B in atTop, ∀ s : ℝ, s^4 ≤ 1/2 → ∀ i : Fin 3, 1 ≤ B * G d s i ∧ |G d s i| ≤ B := by
  have ht := oval_constants d.τpos d.geom.ovals
  have hm : ∀ᶠ B : ℝ in atTop, ∀ i, |gamma0 d.τ i| ≤ B :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  filter_upwards [ht,hm] with B hb hu s hs i
  obtain ⟨ρ,h⟩ := hb
  have hw := Tuning.width_bounds i.succ
  have hp : 0 < width i.succ := by linarith [hw.1]
  have hf : 1/4 ≤ (1-s^4)/width i.succ := by
    rw [le_div_iff₀ hp]
    linarith [hw.2]
  have hg : |(1-s^4)/width i.succ| ≤ 1 := unit_div _ (by
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-s^4)]
    linarith [show 0 ≤ s^4 by positivity])
  unfold G
  constructor
  · linarith only [mul_le_mul hf (h.lower i) (by norm_num) (by linarith)]
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hg).trans (hu i)

structure Taylor (a : Arc d i j) (B x : ℝ) : Prop where
  value : |a.h x| ≤ B * |x|^4
  coeff : |gamma0 d.τ i * kappa j| ≤ B
  expansion : |a.h x - (gamma0 d.τ i * kappa j)*x^4| ≤ B*|x|^5

theorem arc_taylor (a : Arc d i j) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ x in 𝓝 (0:ℝ), Taylor a B x := by
  obtain ⟨K,hK,hh⟩ := a.estimates
  obtain ⟨D,hD,hd⟩ := oval_jet (i,j) (d.geom.ovals (i,j))
  have hg : Tendsto (fun x => (x,a.h x)) (𝓝 0) (𝓝 (0:Oval.Plane)) := by
    have h : ContinuousAt (fun x => (x,a.h x)) (0:ℝ) := continuousAt_id.prodMk a.smooth_zero.continuousAt
    simpa only [a.zero] using! h.tendsto
  let B := 1+K+D+|gamma0 d.τ i*kappa j|
  have hu : 0 ≤ |gamma0 d.τ i*kappa j| := abs_nonneg _
  refine ⟨B,by unfold B; linarith,?_⟩
  filter_upwards [hh,hg.eventually hd,a.graph 0 ⟨neg_nonpos.mpr a.pos.le,a.pos.le⟩] with x hx hy hz
  have hKB : K ≤ B := by unfold B; linarith
  have hDB : D ≤ B := by unfold B; linarith
  exact ⟨hx.2.2.2.1.trans (mul_le_mul_of_nonneg_right hKB (by positivity)),by unfold B; linarith,
    (hy hz).trans (mul_le_mul_of_nonneg_right hDB (by positivity))⟩

theorem Normal.central (n : Normal a s U V C τ z φ E J)
    (hs : 0 < s) (hs' : s ≤ 1) (hc : 1 ≤ C) (hb : 1 ≤ B) (hw : 0 ≤ W)
    (hu : |U| ≤ 1) (hh : 1 ≤ H) (hx : |x-digit j| ≤ H*s) (ht : H*s ≤ τ)
    (htay : Taylor a B (E x))
    (ha : |(x-digit j-s*U/width i.castSucc) - s*T| ≤ W*s^3)
    (hT : |T| ≤ M) (hm : M ≤ W+C) :
    |increment a s E J x| ≤ (B*(H+1+C)^4 + C)*s^4 ∧
    |increment a s E J x - s^4*(G d s i*T^4*kappa j + s*response d i j z φ)| ≤
      (64*B*(W+C)^5 + C*(1+H))*s^4*(s^2 + s*M^5) := by
  have hB : 0 ≤ B := by linarith
  have hC : 0 ≤ C := by linarith
  have hH : 0 ≤ H := by linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans hT
  have hv : |E x| ≤ (H+1+C)*s := by
    linarith [(n.argument hs hs' hc hu (hx.trans ht))]
  have hh' : |(1-s^4)/width i.succ| ≤ 1 := unit_div _ (by
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hs.le hs'))]
    linarith [show 0 ≤ s^4 by positivity])
  have hr (q : ℝ) : |(1-s^4)/width i.succ * q| ≤ |q| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hh'
  constructor
  · unfold increment
    refine (abs_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ((hr _).trans (htay.value.trans ?_)) ?_
    · have hp := pow_le_pow_left₀ (abs_nonneg _) hv 4
      rw [mul_pow] at hp
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hp hB
    · rw [abs_mul,abs_of_pos (by positivity : 0 < s^5),mul_comm C]
      exact mul_le_mul (pow_le_pow_of_le_one hs.le hs' (by decide)) (n.shift _ (hx.trans ht)).value
        (abs_nonneg _) (by positivity)
  · have hl : |E x-s*T| ≤ (W+C)*s^3 := by
      have he := (n.location x (hx.trans ht)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hs.le hs' (by decide : (3:ℕ) ≤ 4)) hC)
      rw [abs_le]
      constructor <;> linarith [abs_le.mp he,abs_le.mp ha]
    have hq := central_taylor (by linarith : 1 ≤ W+C) hs hs' hl htay.coeff htay.expansion hT hm
    have hu' := (n.variation x (hx.trans ht)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx) hC)
    have he : increment a s E J x - s^4*(G d s i*T^4*kappa j + s*response d i j z φ) =
        (1-s^4)/width i.succ * (a.h (E x) - s^4*(gamma0 d.τ i*kappa j*T^4)) +
        s^5*(J x - response d i j z φ) := by unfold increment G; ring
    rw [he,add_mul _ (C*(1+H)),add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((hr _).trans hq) ?_)
    rw [abs_mul,abs_of_pos (by positivity : 0 < s^5)]
    linarith only [mul_le_mul_of_nonneg_left hu' (show 0 ≤ s^5 by positivity),
      show 0 ≤ C*(1+H)*s^5*M^5 by positivity]

#print axioms Normal.central
#print axioms gamma_bounds
#print axioms arc_taylor

theorem uniform_taylor (A : Arcs d) :
    ∃ r B : ℝ, 0 < r ∧ 1 ≤ B ∧ ∀ x, |x| ≤ r → ∀ i j, Taylor (A i j) B x := by
  choose D hD hd using fun i j => arc_taylor (A i j)
  have hu : ∀ᶠ x : ℝ in 𝓝 0, ∀ i j, Taylor (A i j) (D i j) x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hd i j
  have ht : ∀ᶠ B in atTop, ∀ i j, D i j ≤ B :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_ge_atTop _
  obtain ⟨B,hB,hh⟩ := ((eventually_ge_atTop (1:ℝ)).and ht).exists
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hu
  refine ⟨r,B,hr,hB,fun x hx i j => ?_⟩
  have he := h (show x ∈ Metric.closedBall 0 r by
    simpa [Metric.mem_closedBall,Real.norm_eq_abs] using hx) i j
  exact ⟨he.value.trans (mul_le_mul_of_nonneg_right (hh i j) (by positivity)),
    he.coeff.trans (hh i j),he.expansion.trans
      (mul_le_mul_of_nonneg_right (hh i j) (by positivity))⟩

#print axioms uniform_taylor
end Closing.PerturbArc

