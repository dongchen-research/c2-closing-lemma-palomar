module

public import ClosingVerification.StripObservedScales
public import ClosingVerification.ClockVisitEstimates
public import ClosingVerification.SaddleRates

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The sharp estimates use the same calibrated frame, the same clock
parameters and the same seed as the original periodic orbit estimates. -/
noncomputable section
namespace Closing.StripObserved
open Filter Topology Set Function Filtration Carry StripGate StripOrbit StripPeriodic
open Global Local Local.Split Mixed Mixed.Frame Angular StripDomain Saddle
open scoped NNReal
set_option maxHeartbeats 1900000

section Controls
variable {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
   [NormedAddCommGroup W] [NormedSpace ℝ W]
   {G : Space X Y ℝ W → Space X Y ℝ W} {O : X ≃ₗᵢ[ℝ] X}
   {T H β A Λ σ D t : ℝ} {ε : ℝ≥0}

theorem controls_of_box (b : BoxForm G O β A Λ (2*σ) T ε) (h : size H ≤ T)
    (hb : Local.Split.Budget β A (4*σ) (size H) D (8*size H) ε t) :
    Controls G O H β A D t := by
  intro n x hx hs
  have he : Local.Split.Segment x n O b.H b.M β A ε b.u :=
    ⟨b.hc,b.hp,b.ha,b.hb,(b.dh.trans b.scale).le,(b.dm.trans b.speed).le,b.unstable,b.stable,b.gap,
      fun i hi => (hs i hi).trans (b.step _ ((hx i hi.le).trans h))⟩
  exact good_path he hb (by linarith [b.dm]) hx

theorem plane_of_box (b : BoxForm G O β A Λ σ T ε)
    {x : Space X Y ℝ W} (hx : ‖x‖ ≤ T) (hz : x.1.2 = 0) : (G x).1.2 = 0 := by
  rw [b.step x hx,Prod.fst_add,Prod.snd_add,b.hp.l x hz]
  simp [hz]

theorem on_boxes {f : Global.Diff} {C : Frame f} {r : Local.Rates}
    {β γ θ A B : Global.Diff → ℝ} {L V : Set Model}
    (hb : Boxes f r L V C β γ θ A B)
    (h₁ : β f = r.b) (h₂ : γ f = r.b) (h₃ : A f = r.a) (h₄ : B f = r.a)
    (c₁ : ContinuousAt β f) (c₂ : ContinuousAt γ f)
    (c₃ : ContinuousAt A f) (c₄ : ContinuousAt B f)
    (hl : IsCompact L) (hv : IsCompact V)
    (hr : Regime r) (hH : 0 < H) (D : ℝ) (ht : 0 < t) :
    ∀ᶠ g in 𝓝 f, StripPeriodic.Invariant C g L V ∧
      ∃ P Q, Local.Split.Agrees C g L V P Q ∧
        Controls P (LinearIsometryEquiv.refl ℝ ℝ) H (β g) (A g) D t ∧
        Controls Q (rotation (θ g)) H (γ g) (B g) D t := by
  obtain ⟨J,hJ⟩ := hl.exists_bound_of_continuousOn atP.continuous.continuousOn
  obtain ⟨K,hK⟩ := hv.exists_bound_of_continuousOn atQ.continuous.continuousOn
  let T := max (size H) (max J K)
  have hs : size H ≤ T := le_max_left _ _
  have hT := (size_pos hH).trans_le hs
  have hj : J ≤ T := (le_max_left J K).trans (le_max_right _ _)
  have hk : K ≤ T := (le_max_right J K).trans (le_max_right _ _)
  obtain ⟨η,hη,hbudget⟩ := Local.Split.budget (σ := 4*r.σ) c₁ c₃
    (by rw [h₁];exact r.hb) (by rw [h₃];exact r.ha)
    (by rw [h₁];exact hr.stable) (by rw [h₃];exact hr.unstable)
    (by rw [h₃,h₁];exact hr.fast) (size_pos hH) D ht
  have ha := hbudget.self_of_nhds
  have hq : Local.Split.Budget (γ f) (B f) (4*r.σ) (size H) D (8*size H) η t := by
    rwa [h₂,← h₁,h₄,← h₃]
  have hq' := Local.Split.budget_eventually c₂ c₄ (u := fun _ => η) continuousAt_const hq
  filter_upwards [hb T η hT hη ha.gap,hbudget,hq'] with g hg hp hq
  obtain ⟨P,Q,hg,⟨bp⟩,⟨bq⟩⟩ := hg
  refine ⟨⟨?_,?_⟩,P,Q,hg,controls_of_box bp hs hp,controls_of_box bq hs hq⟩
  · intro x hx hz
    have he := plane_of_box bp ((hJ x hx).trans hj) hz
    rw [← hg.p x hx] at he
    exact he
  · intro x hx hz
    have he := plane_of_box bq ((hK x hx).trans hk) hz
    rw [← hg.q x hx] at he
    exact he

#print axioms on_boxes
end Controls


section Actual
variable {Δ b R s σ l δ t F E D L H : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
   {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
   {z : Fold.ClockSeed a p} {P Q : Global.Diff → ℝ}

theorem rates (h : Budget d b s F E D L) (hb' : b < 1/100)
    (hv : Values a p C z P Q t)
    {γ A B : Global.Diff → ℝ}
    (hγ : γ (nominal a p) = b) (hA : A (nominal a p) = b/s^4)
    (hB : B (nominal a p) = b/s^4)
    (cγ : ContinuousAt γ (nominal a p)) (cA : ContinuousAt A (nominal a p))
    (cB : ContinuousAt B (nominal a p))
    (he : ∀ g, z.ratio g = γ g / z.β g ∧ P g = z.β g / A g ∧ Q g = z.β g / B g) :
    ∀ᶠ g in 𝓝 (nominal a p), RatesAt s b Δ D (z.β g) (γ g) (A g) (B g) := by
  let f := nominal a p
  have hb := h.base
  have hs := h.margins.pos
  have h₁ : 1 < b/s^4 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [a.scale.exp]
  obtain ⟨cβ,_,cρ⟩ := z.varies
  obtain ⟨hβ,_,hρ⟩ := z.nominal
  have hr : ∀ᶠ g in 𝓝 f, |z.ratio g-1| < s^9 := by
    have hn : |z.ratio f - 1| < s^9 := by rw [hρ,sub_self,abs_zero]; positivity
    exact (cρ.sub continuousAt_const).abs.eventually (gt_mem_nhds hn)
  have near (W : Global.Diff → ℝ) (hw : W f = s^4) (cw : ContinuousAt W f) :
      ∀ᶠ g in 𝓝 f, |W g/s^4-1| < s^4/4 ∧ W g*(D+s^9) < Δ := by
    have hn : |W f/s^4-1| < s^4/4 := by
      rw [hw,div_self (pow_pos hs 4).ne',sub_self,abs_zero]; positivity
    exact (((cw.div_const _).sub continuousAt_const).abs.eventually (gt_mem_nhds hn)).and
      ((cw.mul_const _).eventually (gt_mem_nhds (by change W f*(D+s^9) < _; rw [hw];exact h.deep)))
  filter_upwards [hr,near P hv.np hv.cp,near Q hv.nq hv.cq,
    cβ.eventually (lt_mem_nhds (show b/2 < z.β f by rw [hβ]; linarith)),
    cβ.eventually (gt_mem_nhds (show z.β f < 1/16 by rw [hβ]; linarith)),
    cγ.eventually (lt_mem_nhds (show 0 < γ f by rw [hγ];exact hb)),
    cγ.eventually (gt_mem_nhds (show γ f < 1/16 by rw [hγ];linarith)),
    cA.eventually (lt_mem_nhds (show 1 < A f by rw [hA];exact h₁)),
    cB.eventually (lt_mem_nhds (show 1 < B f by rw [hB];exact h₁))]
    with g hρ hP hQ hbp hbq hgp hgq ha hb
  obtain ⟨e₁,e₂,e₃⟩ := he g
  rw [e₁] at hρ
  rw [e₂] at hP
  rw [e₃] at hQ
  exact ⟨hbp.le,hbq.le,hgp,hgq.le,ha.le,hb.le,hρ.le,hP.1.le,hQ.1.le,hP.2.le,hQ.2.le⟩

def PreciseVisits (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s)
    (C : Frame (nominal a p)) (z : Fold.ClockSeed a p)
    (P Q : Global.Diff → ℝ) (F L : ℝ) : Prop :=
  ∀ c : Verified a p C, ∀ᶠ g : Global.Diff in 𝓝 (nominal a p),
    ∀ root ∈ (a.member p).regions.O, ∀ vs,
    OrbitList (g : M → M) (a.member p).regions root vs →
    let u := c.recentered.seed (s^4) z.β z.θ z.ratio g
    ∀ i, Switch.magnitude s i u ≤ 1 →
    let X := Switch.atLevel s u i 0
    PreciseAt d (g : M → M) (a.member p).regions root (readings C g) s
      (P g) (Q g) F L (Window.U X) (Window.W X) i


theorem actual_precise (h : Budget d b s F E D L) (hb' : b < 1/100)
    (hab : Regime a.r) (hl : a.r.lam < σ) (hu : σ ≤ 1) (hr : σ ≤ (b/2)^2)
    (hb : R * σ ≤ s^9/3 * (b/2)^2) (hH : 0 < H)
    (hv : Values a p C z P Q t) (hen : Entrances a p C H (s^9/2)) :
    PreciseVisits a p C z P Q F L := by
  obtain ⟨w,γ,A,B,H₀,ε₀,hγ,hA,hB,cγ,cA,cB,he,hbox,_,har⟩ := hv.prepared
  have hrate := rates h hb' hv hγ hA hB cγ cA cB he
  have hs := h.margins.pos
  have hctrl := on_boxes hbox (z.nominal.1.trans a.rate.symm) (hγ.trans a.rate.symm)
    (hA.trans a.expansion.symm) (hB.trans a.expansion.symm)
    z.varies.1 cγ cA cB w.hp (w.hq.image ((form a p).step 3).continuous) hab hH D (pow_pos hs 9)
  have ht := tail_bound a p C z.β w.hp w.hq w.ip w.iq w.cp (q_convex _ w.cq)
    hv.hp hv.hq hl hu (zero_le_one.trans a.radius) hr hb
  intro c
  filter_upwards [har,hen,hrate,hctrl,ht,
    periodic_raw_signed c.toSolution h hv.hp z.β z.θ z.ratio]
    with g har hen hrates hctrl htail hgate root hx vs ho u i hi X x hret
  have hgood : c.toSolution.good z.β z.θ z.ratio g i 0 :=
    (Switch.mass_eq s u (fun _ => 0) i).trans_le hi
  obtain ⟨hρ,hp,hq⟩ := he g
  obtain ⟨hinv,P',Q',ha,hP,hQ⟩ := hctrl
  have hh := hret.2.1
  simp only [high,decide_eq_true_eq] at hh
  obtain ⟨hstay,hstay',hQ₀⟩ := stays (har root hx vs ho) hret
  have hP₀ : ‖(pPath C g x.1 0).2‖ ≤ R := by
    have hu' := (w.ip (hstay 0 (by omega)).1).2.2
    exact (norm_snd_le ((pPath C g x.1 0).1.2.2,(pPath C g x.1 0).2)).trans hu'.le
  have hstrong := htail hrates.bp (w.planes hinv) i x.2.1 x.2.2
    (by omega) (by omega) _ _ hstay hstay' hP₀ hQ₀
  rw [q_terminal] at hstrong
  have raw := hgate hrates.bp hrates.bq (by rw [hρ];exact hrates.ratio)
    (atSwitch g x.1 x.2) (on_switch hx ho hret) i 0 hgood hstrong
  have hΔ : Δ ≤ 1/128 := by linarith [h.margins.angle]
  have hsteps := full_steps (hen root hx vs ho i x.1 x.2 hret) ha hstay hstay' hP hQ
    (hrates.deepP.trans hΔ) (hrates.deepQ.trans hΔ)
  rw [hp,hq]
  refine h.precise hrates (by omega) (by omega) rfl rfl hsteps ?_
  rw [q_terminal,← hρ]
  exact raw

#print axioms actual_precise


/-- The scale is chosen after the clock and gate constants. The strong
rates can depend on the scale, and precede the family and the frame.
No calibration is repeated in a new frame. -/
theorem uniform_precise (d : Switch.Data Δ) (hb : 0 < b) (hb' : b < 1/100)
    (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1/1024) (R δ : ℝ) (K : Set Concrete.V) :
    ∃ F L : ℝ, 1 ≤ L ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ l ∈ Ioo 0 σ,
      ∀ (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s)
        (C : Frame (nominal a p)) (z : Fold.ClockSeed a p) (P Q : Global.Diff → ℝ) (t : ℝ),
        Values a p C z P Q t → PreciseVisits a p C z P Q F L := by
  obtain ⟨F,E,D,L,_,hL,hbud⟩ := budget d hb hΔ hΔ'
  obtain ⟨H,hH,he⟩ := all_entrances R
  have h₁ : ∀ᶠ s : ℝ in 𝓝 0, 2*s^4 < b :=
    (show Continuous (fun s : ℝ => 2*s^4) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hb))
  refine ⟨F,L,hL,?_⟩
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,hbud] with s hs h
  have hsp := h.margins.pos
  have h₂ : ∀ᶠ σ : ℝ in 𝓝 0, b/s^4*(4*σ) < b :=
    (show Continuous (fun σ : ℝ => b/s^4*(4*σ)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hb))
  filter_upwards [Fold.saddle_rates d hb hb' hsp R δ K,he (s^9/2) (by positivity),
    h₂.filter_mono nhdsWithin_le_nhds] with σ hσ hen hlt l hl a p C z P Q t hv
  obtain ⟨hgap,hla,hu,hr,hbσ⟩ := hσ l hl a
  have hreg : Regime a.r := by
    refine ⟨hgap,by rw [a.rate]; linarith,?_,by rwa [a.expansion,a.transverse,a.rate]⟩
    rw [a.expansion,inv_div,div_lt_iff₀ hb]
    linarith
  exact actual_precise h hb' hreg hla hu hr hbσ (zero_lt_one.trans_le hH) hv (hen a p C hv.hp)

#print axioms uniform_precise

end Actual
end Closing.StripObserved
