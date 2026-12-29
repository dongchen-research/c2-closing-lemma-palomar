module

public import ClosingVerification.PerturbRowsCompare
public import ClosingVerification.RoundInduction

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Assemble the measured and central estimates into the one-step rule.
The remaining inputs concern the physical cells, the realized chains
and their identification with visits, including the stable endpoints. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox DigitsReal Nominal.Rows CarryImprovement
set_option maxHeartbeats 1600000

variable {s D A P H B W Δ τ C L a p q t ρ v : ℝ}
  {d : Switch.Data Δ} {arc : Nominal.Arcs d} {x : StripStep.Entry}
  {f E J : Perturb.Arcs} {X : State} {g : CellsAt}

structure Scale (arc : Nominal.Arcs d) (s L P : ℝ) where
  A : ℝ
  ρ : ℝ
  τ : ℝ
  D : ℝ
  C : ℝ
  B : ℝ
  W : ℝ
  H : ℝ
  gain : Gain d.τ A ρ s
  fine : Fine s D A L Δ
  large : 1 ≤ D
  coeff : 15*D ≤ P
  loose : A ≤ P
  wide : 10+10*D ≤ W
  enough : 1200*roundConstant A ≤ W
  small : P*s ≤ 1
  rates : ∀ p q t a, |p/s^4-1| ≤ s^4/2 → |q/s^4-1| ≤ s^4/2 → 0 ≤ t →
    512*t ≤ s^4 → 12*s^4 ≤ a → Rates s τ p q t a (shiftBound A) H B D (slopeBound A ρ) Δ
  arcs : ∀ (x : StripStep.Entry), Window.mass x ≤ 1 → ∃ E J : Perturb.Arcs,
    PerturbArc.Central arc s (Window.U x) (Window.W x) τ C H W P (Window.z x)
      (Window.jet x) E J ∧
    Low s τ (shiftBound A) H B (PerturbArc.family arc s (Window.U x) (Window.W x) E J)

/-- Choose every constant before shrinking s. The weight and curvature
bounds in this statement are simultaneous for all levels. -/
theorem scales (arc : Nominal.Arcs d) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1) (L : ℝ) :
    ∀ᶠ P : ℝ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, Nonempty (Scale arc s L P) := by
  obtain ⟨A,⟨ρ,hρ,hg⟩,hA⟩ := ((gains d).and (eventually_ge_atTop (512:ℝ))).exists
  obtain ⟨τ,C,hτ,hC,hu⟩ := PerturbArc.uniform_comparison arc
  have ha := (constants (show 1 ≤ A by linarith)).2
  have hv : 3 ≤ shiftBound A := by unfold shiftBound;linarith
  let H := 7+7*shiftBound A
  obtain ⟨B,hB,hb⟩ := hu H (by unfold H;linarith)
  let D := 147456*(2*B+2)
  let W := max (10+10*D) (1200*roundConstant A)
  have hD : 1 ≤ D := by unfold D;linarith
  have hW : 10+10*D ≤ W := le_max_left _ _
  have hr := rates hτ (show 0 ≤ shiftBound A by linarith) (show 7+7*shiftBound A ≤ H from le_rfl)
    (show 0 ≤ B by linarith) hΔ (show 147456*(2*B+2) ≤ D from le_rfl) (slopeBound A ρ)
  filter_upwards [hb W (by linarith),eventually_ge_atTop (15*D),eventually_ge_atTop A]
    with P hu' hp hpa
  have ev (c : ℝ) : ∀ᶠ s : ℝ in 𝓝[>] 0, c*s ≤ 1 := by
    have hc : Continuous (fun s : ℝ => c*s) := by fun_prop
    exact ((hc.tendsto 0).eventually (ge_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1/16 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/16))
  filter_upwards [hu',hr,hg,he,ev P,ev L,ev D] with s hcoeff hrate hgain hs hps hls hds
  refine ⟨⟨A,ρ,τ,D,C,B,W,H,hgain,⟨hgain.pos,hs,hds,by linarith,hls,hA,hΔ'⟩,hD,hp,hpa,hW,
    le_max_right _ _,hps,hrate,?_⟩⟩
  intro x hx
  have hj : ‖Window.jet x‖ ≤ 1 := by
    have hr := StripStep.head_good hx
    rw [Prod.norm_def] at hr
    exact (max_le_iff.mp hr).1
  have hw := (max_le_iff.mp hx).2
  obtain ⟨E,J,h₁,h₂⟩ := hcoeff (Window.z x) (Window.jet x) (Window.U x) (Window.W x) hj
    (by linarith [abs_nonneg (Window.W x)]) (by linarith [abs_nonneg (Window.U x)])
  exact ⟨E,J,h₁,PerturbArc.low_weaken h₂ hgain.pos hv⟩

def EndsObserved (X : State) (s Δ : ℝ) : Prop :=
  ∀ e, ∃ (x : Ends) (y z : ℝ) (i j : Fin 4), x ∈ bset (s^4) e ∧
    x.1 = StripOrbit.cell (s^4) e z ∧ X.F x = StripOrbit.cell (s^4) e y ∧
    |y - digit i| ≤ 2*Δ ∧ |z - digit j| ≤ 2*Δ ∧ |z| ≤ 21/10

structure Parameters (s p q t a : ℝ) : Prop where
  prate : |p/s^4-1| ≤ s^4/2
  qrate : |q/s^4-1| ≤ s^4/2
  start : |q/s^4-1| ≤ s^6
  finish : |s^4/p-1| ≤ s^6
  fast : 0 ≤ t
  tiny : 512*t ≤ s^4
  stable : 12*s^4 ≤ a

namespace Scale
variable (u : Scale arc s L P)
def TestedAt (u : Scale arc s L P) (x : StripStep.Entry) (X : State) (p q t a : ℝ)
    (g : CellsAt) (f E J : Perturb.Arcs) :=
  Comparison X s u.τ p q t a u.A u.ρ u.H u.B u.D P u.W u.C g f arc x E J

theorem gain_at (h : Parameters s p q t a) :
    Rates s u.τ p q t a (shiftBound u.A) u.H u.B u.D (slopeBound u.A u.ρ) Δ :=
  u.rates _ _ _ _ h.prate h.qrate h.fast h.tiny h.stable


theorem progress (h : Parameters s p q t a)
    (ho : Valid X s u.D) (hx : Window.mass x ≤ 1)
    (hr : Tracks d s L x X) {Z : State → Prop}
    (hc : Improved X s u.A u.ρ x → ∀ E J : Perturb.Arcs,
      PerturbArc.Central arc s (Window.U x) (Window.W x) u.τ u.C u.H u.W P (Window.z x)
        (Window.jet x) E J →
      let f := PerturbArc.family arc s (Window.U x) (Window.W x) E J
      Low s u.τ (shiftBound u.A) u.H u.B f →
      ∃ g : CellsAt, (∀ i j, Estimate (s^4) u.τ (error s) f i j (g j i)) ∧
        (u.TestedAt x X p q t a g f E J →
          let Y := advance X (s^4) u.τ p q t a v g
          Z Y ∧ EndsObserved Y s Δ)) :
    ∃ Y, Z Y ∧ Valid Y s u.D ∧ Nonempty (StripStep.Readings d.τ P s x (centers X s)) ∧
      Nonempty (StripStep.Comparison d.response P s x (centers X s) (Window.weightedD (centers Y s))) ∧
      StripStep.EndData Δ (disp Y s) := by
  obtain ⟨r⟩ := u.fine.readings ho hr
  have hd : 7*u.D ≤ P := by linarith [u.large,u.coeff]
  obtain ⟨h₀,h₁⟩ := u.gain.control ho u.fine.slope u.fine.Dpos r hx u.loose hd
  obtain ⟨E,J,hs,hl⟩ := u.arcs x hx
  obtain ⟨g,he,hnext⟩ := hc h₀ E J hs hl
  have hk := u.gain_at h
  obtain ⟨_,_,hstep⟩ := observed_step u.gain hk ho u.fine.slope u.fine.Dpos r hx u.loose hd he hl
  have hu : u.TestedAt x X p q t a g (PerturbArc.family arc s (Window.U x) (Window.W x) E J) E J :=
    ⟨hstep,h₀,hs,rfl,u.large,u.coeff,u.wide,u.enough,u.small,h.start,h.finish⟩
  obtain ⟨hz,hend⟩ := hnext hu
  have ho' := hstep.old_bounds v
  exact ⟨_,hz,ho',h₁,Comparison.tested hu v,
    ho'.endData hk.cfg.pos hk.ds hk.obs hk.cfg.fast_nonneg hend⟩

end Scale

section Dynamics
open Filtration Carry StripOrbit
variable {M : Type} {G : M → M} {R : Regions M} {root : M} {vs : List Visit}
  {c : Filtration.Readings M} {seed : Switch.Seed} {i : ℕ}

def Realized (G : M → M) (R : Regions M) (root : M) (c : Filtration.Readings M)
    (s p q : ℝ) (i : ℕ) (X : State) : Prop :=
  ∀ x v, Retained G R i root x v → ∀ y b,
    Gap G R i (G^[duration v] x) y → Retained G R i root y b →
    let w := leave c q (i+1) (G^[duration v] x)
    w ∈ Tuning.intervals (s^4) →
      ∃ j z, z ∈ bset (s^4) j ∧ z.1 = w ∧ X.F z = enter G c p (i+1) y

theorem Realized.aligned (h : Realized G R root c s p q i X)
    (ho : Valid X s D) (he : sensitivity s ≤ s^4/1024) :
    Aligned G R root c s p q i (scalar X) := by
  intro _ x w hw y b hg hb w' hy
  obtain ⟨j,z,hz,h₁,h₂⟩ := h x w hw y b hg hb hy
  have ha := ho.end_error (by unfold sensitivity; positivity) hz
  rw [h₁,h₂] at ha
  exact ha.trans he


/-- Only the physical data at a single level remain. The comparison,
product bound, analytic control and end estimates are consequences. -/
def Physical (u : Scale arc s L P) (p q t a : ℝ) (v : ℕ → ℝ) (seed : Switch.Seed)
    (G : M → M) (R : Regions M) (root : M) (vs : List Visit)
    (c : Filtration.Readings M) (X : State) : Prop :=
  ∃ ok : ℕ → State → Prop, ok 0 X ∧
    ∀ i Y, ok i Y → Valid Y s u.D → Switch.magnitude s i seed ≤ 1 →
      0 < (layer vs i).length → Window.SmallLinks (1/10000) (disp Y s) →
      let x := Switch.atLevel s seed i 0
      Realized G R root c s p q i Y ∧ Tracks d s L x Y ∧
      (Improved Y s u.A u.ρ x → ∀ E J : Perturb.Arcs,
        PerturbArc.Central arc s (Window.U x) (Window.W x) u.τ u.C u.H u.W P (Window.z x)
          (Window.jet x) E J →
        let f := PerturbArc.family arc s (Window.U x) (Window.W x) E J
        Low s u.τ (shiftBound u.A) u.H u.B f →
        ∃ g : CellsAt, (∀ i j, Estimate (s^4) u.τ (error s) f i j (g j i)) ∧
          (u.TestedAt x Y p q t a g f E J →
            let Y' := advance Y (s^4) u.τ p q t a (v i) g
            ok (i+1) Y' ∧ EndsObserved Y' s Δ))

theorem Physical.rule {u : Scale arc s L P} {v : ℕ → ℝ}
    (h : Physical u p q t a v seed G R root vs c X)
    (ho : Valid X s u.D) (hp : Parameters s p q t a) :
    RoundRule d s P seed G R root vs c p q (scalar X) := by
  obtain ⟨ok,h₁,h₂⟩ := h
  let good := fun i f => ∃ Y, ok i Y ∧ Valid Y s u.D ∧ f = scalar Y
  refine ⟨good,⟨X,h₁,ho,rfl⟩,?_⟩
  rintro i _ ⟨Y,hy,h₀,rfl⟩ hm hv hw
  obtain ⟨hr,htracks,hc⟩ := h₂ i Y hy h₀ hm hv hw
  have hx : Window.mass (Switch.atLevel s seed i 0) ≤ 1 := by
    change Window.mass (Switch.trace s seed (fun _ => 0) i) ≤ 1
    rwa [Switch.mass_eq]
  obtain ⟨Y',hz,hvalid,hmeas,hcmp,hends⟩ :=
    u.progress hp h₀ hx htracks (v := v i) (Z := ok (i+1)) hc
  exact ⟨hr.aligned h₀ (u.gain_at hp).align,scalar Y',⟨Y',hz,hvalid,rfl⟩,hmeas,hcmp,hends⟩

end Dynamics
#print axioms scales
#print axioms Scale.progress
#print axioms Physical.rule
end Closing.Fold.Perturb
