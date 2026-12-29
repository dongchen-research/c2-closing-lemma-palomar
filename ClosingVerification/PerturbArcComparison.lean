module

public import ClosingVerification.PerturbArcTaylor

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Low entries of the central comparison, including their shared
coefficient bounds and the exact angular response. -/
noncomputable section
open Filter Set Topology
namespace Closing.PerturbArc
open Angular Fold.Nominal DigitsReal CarryImprovement
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000

variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {s τ C H W P B : ℝ} {a : Arc d i j}

theorem low_weaken {f : Fold.Perturb.Arcs} (h : Fold.Perturb.Low s τ 3 H B f)
    (hs : 0 < s) (hc : 3 ≤ C) : Fold.Perturb.Low s τ C H B f := by
  refine ⟨h.wide,fun i j x hx => ?_⟩
  obtain ⟨hv,hd⟩ := h.tight i j x hx
  exact ⟨hv.trans (mul_le_mul_of_nonneg_right hc hs.le),hd⟩

structure Central (A : Arcs d) (s U V τ C H W P : ℝ) (ang : Switch.Ang) (φ : Switch.Params)
    (E J : Fold.Perturb.Arcs) : Prop where
  normal : ∀ i j, Normal (A i j) s U V C τ (System.angles ang) φ (E i j) (J i j)
  hg : ∀ i, 1 ≤ P * G d s i
  upper : ∀ i, |G d s i| ≤ P
  bound : ∀ j, |d.response.output ang φ j| ≤ P
  error : ∀ (i : Fin 3) (j : Fin 4) (x T M : ℝ), |x-digit j| ≤ H*s →
      |x-digit j-s*U/width i.castSucc-s*T| ≤ W*s^3 → |T| ≤ M → M ≤ W →
      |increment (A i j) s (E i j) (J i j) x| ≤ P*s^4 ∧
      |increment (A i j) s (E i j) (J i j) x -
        s^4*(G d s i*T^4*kappa j + s*response d i j (System.angles ang) φ)| ≤
          P*s^4*(s^2+s*M^5)

theorem uniform_comparison (A : Arcs d) :
    ∃ τ C : ℝ, 0 < τ ∧ 1 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∃ B : ℝ, 1 ≤ B ∧
    ∀ W : ℝ, 0 ≤ W → ∀ᶠ P in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
    ∀ (ang : Switch.Ang) (φ : Switch.Params) (U V : ℝ),
      ‖φ‖ ≤ 1 → |U| ≤ 1 → |V| ≤ 1 → ∃ E J : Fold.Perturb.Arcs,
      Central A s U V τ C H W P ang φ E J ∧
      Fold.Perturb.Low s τ 3 H B (family A s U V E J) := by
  obtain ⟨τ,C,hτ,hC,hA⟩ := uniform_low A
  obtain ⟨r,K,hr,hK,ht⟩ := uniform_taylor A
  have hC₀ : 0 ≤ C := by linarith
  refine ⟨τ,C,hτ,hC,fun H hH => ?_⟩
  obtain ⟨B,hB,h⟩ := hA H hH
  refine ⟨B,hB,fun W hW => ?_⟩
  filter_upwards [gamma_bounds d,eventually_ge_atTop (6*C),
    eventually_ge_atTop (K*(H+1+C)^4+C),
    eventually_ge_atTop (64*K*(W+C)^5+C*(1+H))] with P hp hp₁ hp₂ hp₃
  have tiny {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (h : f 0 < b) :
      ∀ᶠ s : ℝ in 𝓝[>] 0, f s ≤ b :=
    ((hf.tendsto 0).eventually (eventually_le_nhds h)).filter_mono nhdsWithin_le_nhds
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hs' : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 := tiny (f := id) continuous_id zero_lt_one
  have h₁ : ∀ᶠ s : ℝ in 𝓝[>] 0, H*s ≤ τ := tiny (by fun_prop) (by simpa using hτ)
  have h₂ : ∀ᶠ s : ℝ in 𝓝[>] 0, (H+1+C)*s ≤ r := tiny (by fun_prop) (by simpa using hr)
  have h₃ : ∀ᶠ s : ℝ in 𝓝[>] 0, s^4 ≤ 1/2 := tiny (by fun_prop) (by norm_num)
  filter_upwards [h,hs,hs',h₁,h₂,h₃] with s h₀ hs₀ hs₁ hs₂ hs₃ hs₄ ang φ U V hφ hu hv
  obtain ⟨E,J,hn,hl⟩ := h₀ (System.angles ang) φ U V hφ hu hv
  refine ⟨E,J,⟨hn,fun i => (hp s hs₄ i).1,fun i => (hp s hs₄ i).2,?_,?_⟩,hl⟩
  · intro j
    have hj : |digit j-digit j| ≤ τ := by simpa using hτ.le
    have hrow (i : Fin 3) : |response d i j (System.angles ang) φ| ≤ 2*C := by
      have hh := (hn i j).variation (digit j) hj
      rw [sub_self,abs_zero,add_zero] at hh
      have hb := ((hn i j).shift _ hj).value
      rw [abs_le]
      constructor <;> linarith [abs_le.mp hb,abs_le.mp hh,mul_le_of_le_one_right hC₀ hs₁]
    rw [← response_sum,Fin.sum_univ_three,abs_le]
    constructor <;> linarith [abs_le.mp (hrow 0),abs_le.mp (hrow 1),abs_le.mp (hrow 2)]
  · intro i j x T M hx ha hT hm
    have hM : 0 ≤ M := (abs_nonneg _).trans hT
    have he : |E i j x| ≤ r := by
      linarith [(hn i j).argument hs₀ hs₁ hC hu (hx.trans hs₂)]
    obtain ⟨hv,hq⟩ := (hn i j).central hs₀ hs₁ hC hK hW hu hH hx hs₂
      (ht _ he i j) ha hT (by linarith)
    exact ⟨hv.trans (mul_le_mul_of_nonneg_right hp₂ (by positivity)),
      hq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp₃ (by positivity))
        (by positivity))⟩

#print axioms uniform_comparison
end Closing.PerturbArc

