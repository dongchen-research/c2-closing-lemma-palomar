module

public import ClosingVerification.ExponentUniform

@[expose] public section
/-! At a regular point, the growth rate of a vector is the maximum
exponent on its nonzero coordinates in an adapted basis. In reverse
time the same rule applies to the negatives of the exponents.
The result below identifies the multiplicities in any such basis. -/
noncomputable section
namespace Closing.Fold.Exponent
open Filter Function
open scoped Topology
set_option maxHeartbeats 1200000

/-- The maximum is attained on the coordinate support of each nonzero
vector. The logarithmic limit uses the entire orbit. -/
def RegularRates (w : Ends → ℕ → ℝ) (b : Module.Basis (Fin 28) ℝ Ends)
    (χ : Fin 28 → ℝ) : Prop :=
  ∀ x : Ends, x ≠ 0 → (∀ n, 0 < w x n) ∧
    ∃ i : Fin 28, b.repr x i ≠ 0 ∧
      (∀ j, b.repr x j ≠ 0 → χ j ≤ χ i) ∧
      Tendsto (fun n : ℕ => Real.log (w x n) / n) atTop (𝓝 (χ i))

/-- A two-sided Lyapunov spectrum with multiplicity at a regular point. -/
def RegularSpectrum (wF wR : Ends → ℕ → ℝ) (χ : Fin 28 → ℝ) : Prop :=
  ∃ b : Module.Basis (Fin 28) ℝ Ends,
    RegularRates wF b χ ∧ RegularRates wR b (fun i => -χ i)

def SpectrumCounts (χ : Fin 28 → ℝ) : Prop :=
  (Finset.univ.filter (fun i => χ i < 0)).card = 13 ∧
  (Finset.univ.filter (fun i => χ i = 0)).card = 1 ∧
  (Finset.univ.filter (fun i => 0 < χ i)).card = 14

variable {w wF wR : Ends → ℕ → ℝ} {U : Submodule ℝ Ends} {x v : Ends}
  {χ : Fin 28 → ℝ} {b : Module.Basis (Fin 28) ℝ Ends}

private theorem positive_limit (he : ExpandsOn w U) (hx : x ∈ U) (hne : x ≠ 0)
    {a : ℝ} (ht : Tendsto (fun n : ℕ => Real.log (w x n) / n) atTop (𝓝 a)) :
    0 < a := by
  obtain ⟨q,hq,h⟩ := he
  have hx' := norm_pos_iff.mpr hne
  have hq' := zero_lt_one.trans hq
  have hlim : Tendsto (fun n : ℕ => Real.log ‖x‖ / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := hlim.const_add (Real.log q)
  rw [add_zero] at hl
  apply (Real.log_pos hq).trans_le
  apply le_of_tendsto_of_tendsto hl ht
  filter_upwards [h,eventually_gt_atTop 0] with n hn hn'
  have hp : 0 < (n : ℝ) := by positivity
  have hg := Real.log_le_log (mul_pos (pow_pos hq' n) hx') (hn x hx)
  rw [Real.log_mul (pow_pos hq' n).ne' hx'.ne',Real.log_pow] at hg
  have hh := div_le_div_of_nonneg_right hg hp.le
  rw [add_div,mul_div_cancel_left₀ _ hp.ne'] at hh
  exact hh

/-- On any expanding plane, projection onto the strictly positive
coordinates is injective. -/
theorem RegularRates.positive_count (h : RegularRates w b χ) (hu : ExpandsOn w U) :
    Module.finrank ℝ U ≤ (Finset.univ.filter (fun i => 0 < χ i)).card := by
  let A : ↥U →ₗ[ℝ] ({i // 0 < χ i} → ℝ) :=
    LinearMap.pi (fun i : {i // 0 < χ i} => (b.coord i.val).comp U.subtype)
  have hinj : Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,hx⟩ ha
    apply Subtype.ext
    change x = 0
    by_contra hne
    obtain ⟨i,hi,_,ht⟩ := (h x hne).2
    exact hi (congrFun ha ⟨i,positive_limit hu hx hne ht⟩)
  have hr := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi,Fintype.card_subtype] at hr
  exact hr

private theorem total_count (χ : Fin 28 → ℝ) :
    (Finset.univ.filter (fun i => χ i < 0)).card +
    (Finset.univ.filter (fun i => χ i = 0)).card +
    (Finset.univ.filter (fun i => 0 < χ i)).card = 28 := by
  simp only [Finset.card_filter,← Finset.sum_add_distrib]
  have hk (i : Fin 28) :
      (if χ i < 0 then 1 else 0 : ℕ) + (if χ i = 0 then 1 else 0) +
        (if 0 < χ i then 1 else 0) = 1 := by
    rcases lt_trichotomy (χ i) 0 with h|h|h
    · simp [h,h.ne,h.not_gt]
    · simp [h]
    · simp [h,h.ne',h.not_gt]
  simp [hk]

/-- Existence of a nonzero vector of zero forward rate suffices once
the two expanding dimensions account for the other 27 directions. -/
theorem RegularSpectrum.counts_of_zero (h : RegularSpectrum wF wR χ)
    (hf : ExpansionRank wF 14) (hr : ExpansionRank wR 13)
    (hv : v ≠ 0) (hz : ZeroRate (wF v)) : SpectrumCounts χ := by
  obtain ⟨b,hf',hr'⟩ := h
  obtain ⟨U,hu,hu'⟩ := hf.1
  obtain ⟨S,hs,hs'⟩ := hr.1
  have hpos := hf'.positive_count hu
  have hneg := hr'.positive_count hs
  simp only [neg_pos] at hneg
  obtain ⟨i,_,_,hi⟩ := (hf' v hv).2
  have hzero : 0 < (Finset.univ.filter (fun i => χ i = 0)).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,tendsto_nhds_unique hi hz.2⟩⟩
  have htotal := total_count χ
  unfold SpectrumCounts
  omega

theorem RegularSpectrum.counts (h : RegularSpectrum wF wR χ)
    (hf : ExpansionRank wF 14) (hr : ExpansionRank wR 13)
    (hv : v ≠ 0) (hz : ∀ u, ZeroRate (wF u) ∧ ZeroRate (wR u) ↔
      u ≠ 0 ∧ ∃ a : ℝ, u = a • v) : SpectrumCounts χ :=
  h.counts_of_zero hf hr hv ((hz v).mpr ⟨hv,1,(one_smul ℝ v).symm⟩).1

#print axioms RegularSpectrum.counts
end Closing.Fold.Exponent

