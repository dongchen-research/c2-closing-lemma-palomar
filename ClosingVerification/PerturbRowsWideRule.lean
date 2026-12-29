module

public import ClosingVerification.PerturbRowsWide

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A single regular comparison on the wide interval suffices at every recursive step. -/
noncomputable section
open Filter Set Topology Function
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox Nominal.Rows Global Local Mixed Filtration StripPeriodic
open StripOrbit Carry StripObserved
set_option maxHeartbeats 1800000

variable {Δ b R s σ l δ L P t a h p q τ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {arc : Nominal.Arcs d} {u₀ : Rect s}
  {C : Frame (nominal m u₀)} {S : ClockSeed m u₀} {F Q : Global.Diff → ℝ}
  {g : Global.Diff} {root : M} {D : Regions M} {i : ℕ} {X : State} {z : Plan m}
  {e j : Fin 4} {x y : Node M} {vs : List Visit}



variable {H C₀ τ₀ B : ℝ} {seed : Switch.Seed} {k : Scale arc s L P}

theorem WideIndividual.rule
    (h : WideIndividual arc L k.H k.C τ₀ k.τ C g D root z p q seed)
    (hw : Wide k τ₀) (ht : k.τ ≤ τ₀)
    (ho : OrbitList (g : M → M) D root vs)
    (hp : Parameters s p q z.t z.a) (hΔ : 2*Δ ≤ 1/1024)
    (hm : Gates d C g D root p q B L seed) (hf : Fast C g D root z.t)
    (hz : StateAt C g D root z p q 0 X) (hvalid : Valid X s k.D) :
    RoundRule d s P seed (g : M → M) D root vs (readings C g) p q (scalar X) := by
  let good := fun i f => ∃ Y, StateAt C g D root z p q i Y ∧ Valid Y s k.D ∧ f = scalar Y
  refine ⟨good,⟨X,hz,hvalid,rfl⟩,?_⟩
  rintro i _ ⟨Y,hy,ho',rfl⟩ hi hv hs
  let x := Switch.atLevel s seed i 0
  have hx : Window.mass x ≤ 1 := by
    change Window.mass (Switch.trace s seed (fun _ => 0) i) ≤ 1
    rwa [Switch.mass_eq]
  have hprec := hm i hi
  have hk := k.gain_at hp
  have hd := data_of_realized ho hv hprec hΔ hy.realized ho' hk.align hs
  have hr : Tracks d s L x Y := hd.tracks ho hv hprec hy.realized
  obtain ⟨r⟩ := k.fine.readings ho' hr
  have hdp : 7*k.D ≤ P := by linarith [k.large,k.coeff]
  obtain ⟨h₀,h₁⟩ := k.gain.control ho' k.fine.slope k.fine.Dpos r hx k.loose hdp
  obtain ⟨E,J,hwide,hl⟩ := hw x hx
  have hn := narrow hwide ht
  let f := PerturbArc.family arc s (Window.U x) (Window.W x) E J
  choose G he ha using fun e j => h i hi Y hy.left hy.right j e E J hwide.normal
  have he' : ∀ j e, Estimate (s^4) k.τ (error s) f j e (G e j) := fun j e => he e j
  obtain ⟨_,_,hstep⟩ := observed_step k.gain hk ho' k.fine.slope k.fine.Dpos r hx
    k.loose hdp he' hl
  have hu : k.TestedAt x Y p q z.t z.a G f E J :=
    ⟨hstep,h₀,hn,rfl,k.large,k.coeff,k.wide,k.enough,k.small,hp.start,hp.finish⟩
  let Z := advance Y (s^4) k.τ p q z.t z.a (z.radius i) G
  have hz' : StateAt C g D root z p q (i+1) Z := by
    apply hy.next hd hf hu
    intro e x y u
    have hv := hd.measured hprec u
    exact ⟨hv.left,hy.assigned hd hu hx hv (fun j e => ha e j)⟩
  have hend := hd.ends_observed ho hv hprec hz'.realized
  have hvalid' := hstep.old_bounds (z.radius i)
  exact ⟨hy.realized.aligned ho' hk.align,scalar Z,⟨Z,hz',hvalid',rfl⟩,h₁,
    Comparison.tested hu (z.radius i),
    hvalid'.endData hk.cfg.pos hk.ds hk.obs hk.cfg.fast_nonneg hend⟩

theorem WideSingleVisits.rounds (h : WideSingleVisits d b R δ K)
    (hb : 0 < b) (hb' : b < 1/100) (hΔ : 0 < Δ) (hΔ' : 2*Δ ≤ 1/1024) :
    ∀ᶠ P : ℝ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0,
    ∃ l ∈ Ioo 0 σ, ∀ (m : Family d b R s σ l δ K) (u : Rect s)
      (C : Frame (nominal m u)) (S : ClockSeed m u) (F Q : Global.Diff → ℝ),
      (∃ t, 0 < t ∧ Values m u C S F Q t) → Fold.Rounds m u C S F Q P := by
  obtain ⟨B,L,hL,hp⟩ := uniform_precise d hb hb' hΔ (by linarith) R δ K
  obtain ⟨arc,h₁⟩ := h L hL
  obtain ⟨H,C₀,τ₀,hH,hC,hτ₀,h₂⟩ := wide_widths arc hΔ (by linarith) L
  obtain ⟨τ,ha,hτ⟩ := (h₂.and (h₁ H C₀ τ₀ hH hC hτ₀)).exists
  filter_upwards [ha] with P hP
  filter_upwards [hP.and hτ,hp,small_plans (R := R) (δ := δ) (K := K) d arc hb] with s h₁ h₂ h₃
  obtain ⟨⟨k,hkt,hkc,hkh,htk,hw⟩,hκ⟩ := h₁
  obtain ⟨κ,hk,hz⟩ := (hκ.and h₃).exists
  have ht : 0 < s^4/512 := by have := k.fine.pos; positivity
  filter_upwards [hk,hz,h₂,uniform_fast R ht] with σ hc hz' hprec hfast
  obtain ⟨l,hl,hu⟩ := hc
  refine ⟨l,hl,?_⟩
  rintro m u C S F Q ⟨t,ht,v⟩
  obtain ⟨z,h₀,he,hv,hf,hh,ha⟩ := hz' l hl m
  intro w hw' c
  filter_upwards [hu m u C S F Q t ht v z h₀ he hv hf hh ha c,
    hprec l hl m u C S F Q t v c,mark_state z w hw' v,start k h₀ w v,hfast m u C S F Q t v]
    with g hg hp' hm hs hfg root hr vs ho
  rw [← hs.2.2]
  have hx : Fast C g (m.member u).regions root z.t := by rw [hf];exact hfg root hr vs ho
  have hy := hg root hr vs ho
  rw [← hkt,← hkc,← hkh] at hy
  exact hy.rule hw (hkt.le.trans htk) ho hs.1 hΔ' (B := B) (hp' root hr vs ho) hx
    (hm root hr vs ho hx) hs.2.1

theorem wide_round_inputs (hb : 0 < b) (hb' : b < 1/100) (hΔ : 0 < Δ)
    (hΔ' : 2*Δ ≤ 1/1024)
    (h : ∀ᶠ R : ℝ in atTop, ∀ K : Set Concrete.V, IsCompact K →
      ∀ δ : ℝ, Tolerance (equations d) K δ → WideSingleVisits d b R δ K) : RoundInputs d := by
  refine ⟨b,hb,hb',?_⟩
  filter_upwards [h] with R hR K hK δ hδ
  exact (hR K hK δ hδ).rounds hb hb' hΔ hΔ'


#print axioms wide_round_inputs
end Closing.Fold.Perturb
