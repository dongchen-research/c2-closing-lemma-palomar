module

public import ClosingVerification.ClockVisits
public import ClosingVerification.BoxForm

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! A single pair of controlled charts, with the rotation, rates and
parameter continuity required by the strip estimates. -/
noncomputable section
namespace Closing.StripPeriodic
open Angular Local Local.Split Local.Escape Local.Escape.FilterData Mixed Global Filtration Carry
open Filter Topology Set Saddle Saddle.GraphGrowth
open scoped Manifold ContDiff
set_option maxHeartbeats 2000000

open scoped NNReal

def Boxes (f : Global.Diff) (r : Rates) (L V : Set Model)
    (C : Frame f) (β γ θ A B : Global.Diff → ℝ) : Prop :=
  ∀ (T : ℝ) (η : ℝ≥0), 0 < T → 0 < η → (1:ℝ)/2+2*η < 1 →
    ∀ᶠ g in 𝓝 f, ∃ P Q, Local.Split.Agrees C g L V P Q ∧
      Nonempty (BoxForm P (LinearIsometryEquiv.refl ℝ ℝ) (β g) (A g)
        (2*r.lam) (2*r.σ) T η) ∧
      Nonempty (BoxForm Q (rotation (θ g)) (γ g) (B g)
        (2*r.lam) (2*r.σ) T η)

structure Calibrated (f : Global.Diff) (r : Rates) (L V : Set Model)
    (C : Frame f) (β γ θ A B : Global.Diff → ℝ) (H D ε : ℝ) : Prop where
  hp : RegularAt f (fun q => ⇑(C.P q))
  hq : RegularAt f (fun q => ⇑(C.Q q).symm)
  base : β f = r.b ∧ γ f = r.b ∧ θ f = Local.phase ∧ A f = r.a ∧ B f = r.a
  cont : ContinuousAt β f ∧ ContinuousAt γ f ∧ ContinuousAt θ f ∧ ContinuousAt A f ∧ ContinuousAt B f
  boxes : Boxes f r L V C β γ θ A B
  steps : ∀ᶠ g in 𝓝 f, StripPeriodic.Invariant C g L V ∧
    ∃ P Q, Local.Split.Agrees C g L V P Q ∧
      Controls P (LinearIsometryEquiv.refl ℝ ℝ) H (β g) (A g) D ε ∧
      Controls Q (rotation (θ g)) H (γ g) (B g) D ε

structure Regime (r : Rates) : Prop where
  gaps : Separated r
  stable : r.b < 1/2
  unstable : r.a⁻¹ < 1/2
  fast : r.a * (4*r.σ) < r.b

variable {s : Formulas} {F : Base ≃ₘ[ℝ] Base}
    {J : Fin 4 → Collar} {R : ℝ} {E : Sample.OutputEquiv}
    {K : Set Concrete.V} {δ H D ε : ℝ} (d : FilterData Fold.box s F J R E K δ)

theorem calibrated (a : Fold.Built s.rates F J) {L U : Set Model}
    (hL : IsCompact L) (hU : IsCompact U) (iL : L ⊆ inner s R 1) (iU : U ⊆ inner s R 3)
    (hr : Regime s.rates) (hH : 0 < H) (D : ℝ) (he : 0 < ε) :
    ∃ C β γ θ A B, Calibrated d.stage.map s.rates L (s.step 3 '' U) C β γ θ A B H D ε := by
  obtain ⟨P,Q,e,m,c,β,γ,θ,A,B,D₁,J₁,D₂,J₂,ho,ep,eq,hp,hq,hθ,hθ',hc,hc',hk,hk'⟩ :=
    actual_clocks d a hL hU iL iU hr.gaps
  have hl : s.rates.lam < s.rates.b := by
    nlinarith [hr.gaps.lam, s.rates.hb,hr.stable]
  have aux {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
      (I : T ≃ₗᵢ[ℝ] T) :
      ‖(multiple s.rates.hl.ne' I).toContinuousLinearMap‖ < s.rates.b := by
    have h := (norm_multiple s.rates.hl.ne' I).1
    rw [abs_of_pos s.rates.hl] at h
    exact h.trans_lt hl
  have ht : s.rates.σ < (4*s.rates.σ)/2 := by linarith [s.rates.hσ]
  have hP := hp.paths (D := D) (B₀ := weakP s.rates) (L₀ := stableP s.rates)
    (T₀ := scalar s.rates) (M₀ := fastP s.rates)
    ep hr.stable hr.unstable (aux (reflection 11))
    ((Local.Split.fast hr.gaps (reflection 1) (LinearIsometryEquiv.refl ℝ Y)).trans_lt ht)
    hr.fast (size_pos hH) he
  have hQ := hq.paths (D := D) (B₀ := weakQ s.rates) (L₀ := stableQ s.rates)
    (T₀ := scalar s.rates) (M₀ := fastQ s.rates)
    eq hr.stable hr.unstable (aux (LinearIsometryEquiv.refl ℝ Y))
    ((Local.Split.fast hr.gaps (LinearIsometryEquiv.refl ℝ ℝ) (reflection 11)).trans_lt ht)
    hr.fast (size_pos hH) he
  refine ⟨c,β,γ,θ,A,B,hc,hc',⟨hp.base.1,hq.base.1,hθ,hp.base.2,hq.base.2⟩,
    ⟨hp.varies.1,hq.varies.1,hθ',hp.varies.2.1,hq.varies.2.1⟩,?_,?_⟩
  · intro T η hT hη hg
    have hΛ : 2*s.rates.lam < s.rates.b := by
      nlinarith [hr.gaps.lam,s.rates.hb,hr.stable]
    have hsig : 2*s.rates.σ < s.rates.a⁻¹ := by
      have h₀ := inv_pos.mpr s.rates.ha
      nlinarith [hr.gaps.sig,hr.unstable]
    have hL' {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
        (I : T ≃ₗᵢ[ℝ] T) :
        ‖(multiple s.rates.hl.ne' I).toContinuousLinearMap‖ < 2*s.rates.lam := by
      have h := (norm_multiple s.rates.hl.ne' I).1
      rw [abs_of_pos s.rates.hl] at h
      linarith [s.rates.hl]
    have hP' := hp.boxForm (B₀ := weakP s.rates) (L₀ := stableP s.rates)
      (T₀ := scalar s.rates) (M₀ := fastP s.rates) ep hr.stable hr.unstable
      (hL' (reflection 11))
      ((Local.Split.fast hr.gaps (reflection 1) (LinearIsometryEquiv.refl ℝ Y)).trans_lt
        (by linarith [s.rates.hσ] : s.rates.σ < 2*s.rates.σ)) hΛ hsig hT hη hg
    have hQ' := hq.boxForm (B₀ := weakQ s.rates) (L₀ := stableQ s.rates)
      (T₀ := scalar s.rates) (M₀ := fastQ s.rates) eq hr.stable hr.unstable
      (hL' (LinearIsometryEquiv.refl ℝ Y))
      ((Local.Split.fast hr.gaps (LinearIsometryEquiv.refl ℝ ℝ) (reflection 11)).trans_lt
        (by linarith [s.rates.hσ] : s.rates.σ < 2*s.rates.σ)) hΛ hsig hT hη hg
    filter_upwards [agreement hL hU ho hc' hk hk',hP',hQ'] with g hg hgp hgq
    exact ⟨_,_,hg,hgp,hgq⟩
  filter_upwards [agreement hL hU ho hc' hk hk',hp.nearby,hq.nearby,hP,hQ]
    with g h hp' hq' hP' hQ'
  exact ⟨h.planes hp'.1 hq'.1,_,_,h,hP',hQ'⟩

#print axioms calibrated
end Closing.StripPeriodic
