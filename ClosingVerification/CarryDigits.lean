module

public import ClosingVerification.CarryBound
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
/-! A uniform robust form of the exact separation in Lemma 2.1. -/
namespace Closing.CarryImprovement
variable [des : Design]
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open DigitsReal Filter Topology
noncomputable section

def Separated (Δ : ℝ) : Prop :=
  ∀ (i j : Fin 4 → Fin 4) (W : V), W ∈ N₀ →
    (∀ e, |W e - width e * (digit (i e) - digit (j e))| ≤ 12*Δ) →
    ∀ e, digit (i e) - digit (j e) = 0

/-- The digit tolerance is independent of all later choices of quadrics. -/
theorem separated_eventually : ∀ᶠ Δ in 𝓝[>] (0:ℝ), Separated Δ := by
  unfold Separated
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  let D : V := fun e => width e * (digit (i e) - digit (j e))
  by_cases h : D ∈ N₀
  · exact Eventually.of_forall fun _ _ _ _ => separation i j h
  have hop := (N₀.isClosed_of_finiteDimensional).isOpen_compl
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hop D h
  have hpos : ∀ᶠ Δ in 𝓝[>] (0:ℝ), 0 < Δ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ Δ in 𝓝[>] (0:ℝ), Δ < ε/12 :=
    (eventually_lt_nhds (by linarith : (0:ℝ) < ε/12)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos,hsmall] with Δ hd hlt W hw he
  have hnorm : ‖W-D‖ ≤ 12*Δ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 12*Δ)).mpr ?_
    intro e
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using he e
  have hmem : W ∈ Metric.ball D ε := by
    rw [Metric.mem_ball,dist_eq_norm]
    linarith
  exact False.elim ((hsub hmem) hw)

theorem choose_delta {ε : ℝ} (he : 0 < ε) :
    ∃ Δ, 0 < Δ ∧ 100*Δ < ε ∧ Separated Δ := by
  have hpos : ∀ᶠ Δ in 𝓝[>] (0:ℝ), 0 < Δ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ Δ in 𝓝[>] (0:ℝ), Δ < ε/100 :=
    (eventually_lt_nhds (by linarith : (0:ℝ) < ε/100)).filter_mono nhdsWithin_le_nhds
  obtain ⟨Δ,hΔ,ht,h⟩ := (hpos.and (hsmall.and separated_eventually)).exists
  exact ⟨Δ,hΔ,by linarith,h⟩

theorem affine_quartic_mem (a l H : ℝ) :
    (fun e => a + l * digit e + H * kappa e) ∈ N₀ := by
  have hc (i : Fin 3) : columns i ∈ N₀ := Submodule.subset_span (Set.mem_range_self i)
  have h := N₀.add_mem (N₀.add_mem (N₀.smul_mem a (hc 0)) (N₀.smul_mem l (hc 1)))
    (N₀.smul_mem H (hc 2))
  convert h using 1
  ext i
  simp [columns]

/-- The scalar data of the observed rounds force the *same* second
digit, and the displacement stays small on the enlarged interval. -/
theorem digit_test {Δ ε a l H : ℝ} {s : Fin 4 → ℝ → ℝ}
    (h : Separated Δ) (hΔ : 0 < Δ) (he : 100*Δ < ε)
    (hmain : ∀ e, |width e * s e 0 - (a + l * digit e + H * kappa e)| ≤ 2*Δ)
    (hends : ∀ e, ∃ (x y : ℝ) (i j : Fin 4),
       |x - digit i| ≤ 2*Δ ∧ |y - digit j| ≤ 2*Δ ∧ |x - y - s e 0| ≤ Δ)
    (hosc : ∀ e t, |t| ≤ 21/10 → |s e t - s e 0| ≤ Δ) :
    ∀ e t, |t| ≤ 21/10 → |s e t| ≤ ε := by
  choose x y i j hi hj hs using hends
  have hd (e) : |s e 0 - (digit (i e) - digit (j e))| ≤ 5*Δ := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (hi e),abs_le.mp (hj e),abs_le.mp (hs e)]
  have hw (e) : |width e| ≤ 2 := width_abs e
  have hz : ∀ e, digit (i e) - digit (j e) = 0 := by
    apply h i j _ (affine_quartic_mem a l H)
    intro e
    have hm := mul_le_mul (hw e) (hd e) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hm
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hm,abs_le.mp (hmain e)]
  intro e t ht
  have hd' := hd e
  rw [hz,sub_zero] at hd'
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hosc e t ht),abs_le.mp hd']

/-- Pass from displacement at zero to the whole chart. -/
theorem s_better {C θ : ℝ} {d : V} {b shift : Three} (h : Rounds C θ d b shift)
    {s : Fin 4 → ℝ → ℝ} (h0 : ∀ i, s i 0 = d i)
    (hder : ∀ i t, |t| ≤ 21/10 → |s i t - s i 0| ≤ 3 * C * θ^3) :
    ∀ i t, |t| ≤ 21/10 → |s i t| ≤ 67*C*θ := by
  intro i t ht
  have hs := hder i t ht
  rw [h0] at hs
  have hθ := scale_small h.one h.pos.le h.tiny
  have ht3 : θ^3 ≤ θ := by simpa using
      (pow_le_pow_of_le_one h.pos.le hθ (by decide : 1 ≤ (3:ℕ)))
  have hb := (improve_core h).2.1 i
  have hm := mul_le_mul_of_nonneg_left ht3 (show 0 ≤ C by linarith [h.one])
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hb,abs_le.mp hs]

#print axioms choose_delta
#print axioms digit_test
#print axioms s_better
end
end Closing.CarryImprovement

