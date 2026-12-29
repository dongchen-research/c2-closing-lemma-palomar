module

public import ClosingVerification.PerturbImplicitNormal

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

noncomputable section
open Filter Set Topology
namespace Closing.PerturbImplicit
open Angular Fold.Nominal PerturbArc
set_option maxHeartbeats 1350000
variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {s t C : ℝ}

def measured (d : Switch.Data Δ) (x : Angular.V) (s : ℝ) (v : Angular.V) :=
  ((1-s^4)*(X v+s^4*Xone v),main d x v)

theorem nominal_inverse {x k : Angular.V} (ht : tangent d x k)
    (h : ∀ v : Angular.V, ‖v‖ ≤ C * ‖readout d x v‖) (hc : 1 ≤ C)
    (hs : s^4 ≤ 1/2) (v : Angular.V) :
    s^4 * ‖v‖ ≤ C * (2+‖X‖*C) * ‖measured d x s v‖ := by
  have hC : 0 < C := by linarith
  let w := v-Xone v • k
  have hw : main d x w = main d x v := by
    have hz : main d x k = 0 := Prod.ext ht.1 (Prod.ext ht.2.1 ht.2.2.1)
    unfold w
    rw [main_sub,hz,smul_zero,sub_zero]
  have hm : Xone w = 0 := by
    unfold w
    rw [map_sub,map_smul,ht.2.2.2.2,smul_eq_mul,mul_one,sub_self]
  have hv : ‖w‖ ≤ C * ‖main d x v‖ := by
    simpa [readout,hm,hw,Prod.norm_def] using h w
  let R := ‖measured d x s v‖
  have h₁ : |(1-s^4)*(X v+s^4*Xone v)| ≤ R := le_max_left _ _
  have h₂ : ‖main d x v‖ ≤ R := le_max_right _ _
  have hx : |X v| ≤ ‖X‖ * (C*R) := by
    have he : X w = X v := by unfold w; rw [map_sub,map_smul,ht.2.2.2.1,smul_zero,sub_zero]
    rw [← he,← Real.norm_eq_abs]
    exact (X.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hv.trans (mul_le_mul_of_nonneg_left h₂ hC.le)) (by positivity))
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-s^4)] at h₁
  have h₃ : |X v+s^4*Xone v| ≤ 2*R := by
    linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg (X v+s^4*Xone v))]
  have h₄ : s^4 * |Xone v| ≤ (2+‖X‖*C)*R := by
    have he : s^4 * |Xone v| = |s^4 * Xone v| := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ s^4)]
    rw [he,abs_le]
    constructor <;> linarith only [abs_le.mp hx,abs_le.mp h₃]
  have hR : 0 ≤ R := norm_nonneg _
  have h₅ : s^4 * ‖main d x v‖ ≤ (2+‖X‖*C)*R := by
    linarith [mul_le_mul_of_nonneg_right hs (norm_nonneg (main d x v)),show 0 ≤ ‖X‖*C*R by positivity]
  apply (mul_le_mul_of_nonneg_left (h v) (show 0 ≤ s^4 by positivity)).trans
  rw [mul_left_comm,mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [readout,Prod.norm_def,Real.norm_eq_abs]
  rcases le_total |Xone v| ‖main d x v‖ with hle | hle
  · rw [max_eq_right hle]
    exact h₅
  · rw [max_eq_left hle]
    exact h₄

def measuredAt (d : Switch.Data Δ) (q : Angular.V) (φ : Switch.Params) (s : ℝ) (v : Angular.V) :=
  ((1-s^4)*(X v+s^4*Xone v),v.1,v.2.1,d.B q v + s^9 • d.ι φ.2.1 v)

def drift (d : Switch.Data Δ) (M : ℝ) :=
  ‖d.system.polarCLM‖*M + ‖linear d‖

theorem loss_measured {x q : Angular.V} {M : ℝ} {φ : Switch.Params}
    (hs : 0 < s) (hφ : ‖φ‖ ≤ 1) (hq : ‖q-x‖ ≤ M*s^9) (v : Angular.V) :
    ‖measured d x s v‖ ≤ ‖measuredAt d q φ s v‖ + drift d M * s^9 * ‖v‖ := by
  have hj : ‖φ.2.1‖ ≤ 1 :=
    (show ‖φ.2.1‖ ≤ ‖φ.2‖ from le_max_left _ _).trans
      ((show ‖φ.2‖ ≤ ‖φ‖ from le_max_right _ _).trans hφ)
  have hl : ‖linear d φ.2.1‖ ≤ ‖linear d‖ :=
    ((linear d).le_opNorm _).trans (mul_le_of_le_one_right (by positivity) hj)
  have hr : ‖s^9 • d.ι φ.2.1 v‖ ≤ s^9*(‖linear d‖*‖v‖) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < s^9)]
    exact mul_le_mul_of_nonneg_left (((linear d φ.2.1).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hl (norm_nonneg _))) (by positivity)
  have hb : ‖d.B (q-x) v‖ ≤ ‖d.system.polarCLM‖*(M*s^9)*‖v‖ :=
    ((d.system.polarCLM _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((d.system.polarCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left hq (by positivity))) (norm_nonneg _))
  have he : measuredAt d q φ s v - measured d x s v =
      (0,0,0,d.B (q-x) v + s^9 • d.ι φ.2.1 v) := by
    simp [measuredAt,measured,main,map_sub,add_sub_right_comm]
  rw [add_comm]
  apply (norm_le_norm_sub_add _ _).trans
  rw [norm_sub_rev,he]
  apply add_le_add _ le_rfl
  simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  exact ((norm_add_le _ _).trans (add_le_add hb hr)).trans_eq (by unfold drift; simp only [Prod.norm_def]; ring)

theorem absorb {x q : Angular.V} {M : ℝ} {φ : Switch.Params}
    (hs : 0 < s) (hφ : ‖φ‖ ≤ 1) (hq : ‖q-x‖ ≤ M*s^9)
    (hc : 0 < C) (ht : 2*C*drift d M*s^5 ≤ 1)
    (hn : ∀ v, s^4 * ‖v‖ ≤ C * ‖measured d x s v‖) (v : Angular.V) :
    ‖v‖ ≤ 2*C/s^4 * ‖measuredAt d q φ s v‖ := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < s^4)]
  have hm := (hn v).trans (mul_le_mul_of_nonneg_left (loss_measured (d := d) hs hφ hq v) hc.le)
  linarith only [hm,mul_le_mul_of_nonneg_right ht (show 0 ≤ s^4 * ‖v‖ by positivity)]

theorem uniform_inverse (a : Arc d i j) {M τ : ℝ} (hm : 1 ≤ M) (ht : 0 < τ) :
    ∃ r N : ℝ, 0 < r ∧ 1 ≤ N ∧ ∀ᶠ s : ℝ in 𝓝[>] 0,
      ∀ (z : Direction) (φ : Switch.Params) (U V : ℝ) (E J : ℝ → ℝ),
      ‖φ‖ ≤ 1 → |U| ≤ 1 → Normal a s U V M τ z φ E J →
      ∀ w, |w-DigitsReal.digit j| ≤ r → ∃ q,
      Reading d i z φ s U V w (low a s U V E J w) q ∧
      ‖q - nominal a z.val (E w)‖ ≤ M*s^9 ∧
      ∀ v, ‖v‖ ≤ N/s^4 * ‖measuredAt d q φ s v‖ := by
  obtain ⟨C,hC,h⟩ := raw_lower a
  obtain ⟨t,ht₁,ht₂⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  let D := C * (2+‖X‖*C)
  have hc : 0 < C := by linarith
  have hd : 0 < D := by unfold D; positivity
  refine ⟨min τ (t/2),2*D,by positivity,by unfold D; linarith [show 0 ≤ ‖X‖*C*C by positivity],?_⟩
  have tiny {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (h : f 0 < b) :
      ∀ᶠ s : ℝ in 𝓝[>] 0, f s ≤ b :=
    ((hf.tendsto 0).eventually (eventually_le_nhds h)).filter_mono nhdsWithin_le_nhds
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hs' : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 := tiny (f := id) continuous_id zero_lt_one
  have h₁ : ∀ᶠ s : ℝ in 𝓝[>] 0, s^4 ≤ 1/2 := tiny (by fun_prop) (by norm_num)
  have h₂ : ∀ᶠ s : ℝ in 𝓝[>] 0, 2*D*drift d M*s^5 ≤ 1 := tiny (by fun_prop) (by norm_num)
  have h₃ : ∀ᶠ s : ℝ in 𝓝[>] 0, (1+M)*s ≤ t/2 := tiny (by fun_prop) (by simp; positivity)
  filter_upwards [hs,hs',h₁,h₂,h₃] with s hs₀ hs₁ hs₂ hs₃ hs₄ z φ U V E J hφ hu n w hw
  obtain ⟨hτ,hwt⟩ := le_min_iff.mp hw
  obtain ⟨q,hq,hq'⟩ := n.read w hτ
  have he : |E w| ≤ t := by
    have h₀ := n.location w hτ
    have hv : |s*U/DigitsReal.width i.castSucc| ≤ s := by
      rw [mul_div_assoc,abs_mul,abs_of_pos hs₀]
      exact mul_le_of_le_one_right hs₀.le (unit_div _ hu)
    have hs₅ : s^4 ≤ s := by simpa using pow_le_pow_of_le_one hs₀.le hs₁ (by decide : (1:ℕ) ≤ 4)
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h₀,abs_le.mp hv,abs_le.mp hwt,
      mul_le_mul_of_nonneg_left hs₅ (by linarith : 0 ≤ M)]
  obtain ⟨hx,hl⟩ := ht₂ (show E w ∈ Metric.closedBall 0 t by
    simpa [Metric.mem_closedBall,Real.norm_eq_abs] using he)
  obtain ⟨k,hk⟩ := path_tangent a z hx
  exact ⟨q,hq,hq',absorb hs₀ hφ hq' hd hs₃ (nominal_inverse hk (hl z) hC hs₂)⟩

#print axioms uniform_inverse
end Closing.PerturbImplicit

