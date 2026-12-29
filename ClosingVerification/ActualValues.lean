module

public import ClosingVerification.ClockVisitEstimates
public import ClosingVerification.SaddleRates

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

noncomputable section
namespace Closing.StripPeriodic
open Filter Topology Set Filtration Carry StripGate StripOrbit Global Local Local.Split
open Mixed Angular StripDomain
set_option maxHeartbeats 1850000
variable {Δ b R s σ l δ t ε H D τ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s)

theorem actual_values (hd : DepthBound d b τ D) (h : Tuned d b s t ε) (hτ : t*s^4 ≤ τ)
    (hab : Regime a.r) (hl : a.r.lam < σ) (hu : σ ≤ 1) (hr : σ ≤ (b/2)^2)
    (hb : R * σ ≤ s^9/3 * (b/2)^2) (hH : 0 < H) (he : 0 < ε)
    (hb' : b < 1/100) (hs : s^4*(D+ε) < 1/128)
    (hen : ∀ C : Frame (nominal a p),
      Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g)) → Entrances a p C H (ε/2)) :
    ∃ C z P Q, Values a p C z P Q t := by
  obtain ⟨w,hw⟩ := steps_on_windows a p hd h hτ hl hu hr hb
  obtain ⟨v,hv⟩ := moving_windows a p
  obtain ⟨C,β,γ,θ,A,B,hc⟩ := calibrated (a.member p) a.base (w.hp.union v.hp) (w.hq.union v.hq)
    (union_subset w.ip v.ip) (union_subset w.iq v.iq) hab hH D he
  have hi : ∀ᶠ g in 𝓝 (nominal a p), Invariant C g w.L ((form a p).step 3 '' w.U) := by
    filter_upwards [hc.steps] with g hg
    exact ⟨fun x hx => hg.1.1 x (Or.inl hx),fun x hx => hg.1.2 x (image_mono subset_union_left hx)⟩
  exact ⟨C,values_of_clocks a p (w := v) hc subset_union_right (image_mono subset_union_right)
    (hv C hc.hp) (hen C hc.hp) (hw C hc.hp hc.hq hi) hb' hs⟩

theorem uniform_values (d : Switch.Data Δ) (hb : 0 < b) (hb' : b < 1/100) (ht : 0 < t)
    (R δ : ℝ) (K : Set Concrete.V) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ l ∈ Ioo 0 σ,
    ∀ (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s), ∃ C z P Q, Values a p C z P Q t := by
  obtain ⟨τ,D,hτ,_,hd⟩ := depth_bound d hb
  obtain ⟨H,hH,he⟩ := all_entrances R
  have h₁ : ∀ᶠ s : ℝ in 𝓝 0, t*s^4 < τ ∧ s^4*(D+1/16) < 1/128 ∧ 2*s^4 < b := by
    apply IsOpen.mem_nhds (s := {s : ℝ | t*s^4 < τ ∧ s^4*(D+1/16) < 1/128 ∧ 2*s^4 < b})
    · simp only [ofPred_and]
      exact (isOpen_lt (by fun_prop) continuous_const).inter
        ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
    · norm_num [hτ,hb]
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,tuned d hb ht] with s hs ht'
  obtain ⟨ε,hε,h⟩ := ht'
  have h₂ : ∀ᶠ σ : ℝ in 𝓝 0, b/s^4*(4*σ) < b :=
    (show Continuous (fun σ : ℝ => b/s^4*(4*σ)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hb))
  filter_upwards [Fold.saddle_rates d hb hb' h.pos R δ K,he (ε/2) (by positivity),
    h₂.filter_mono nhdsWithin_le_nhds] with σ hσ hen hlt l hl a p
  obtain ⟨hgap,hla,hu,hr,hbσ⟩ := hσ l hl a
  have hreg : Regime a.r := by
    refine ⟨hgap,by rw [a.rate]; linarith,?_,by rwa [a.expansion,a.transverse,a.rate]⟩
    have hsp := h.pos
    rw [a.expansion,inv_div,div_lt_iff₀ hb]
    linarith [hs.2.2]
  exact actual_values a p hd h hs.1.le hreg hla hu hr hbσ (zero_lt_one.trans_le hH)
    hε hb' (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_right h.small D)
      (by positivity : 0 ≤ s^4)) hs.2.1) (hen a p)

#print axioms uniform_values
end Closing.StripPeriodic
