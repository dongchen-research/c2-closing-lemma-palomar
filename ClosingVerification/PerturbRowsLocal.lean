module

public import ClosingVerification.PerturbRowsFast
public import ClosingVerification.PerturbRowsUniform

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! One-cell inputs suffice, with the size of the regular interval chosen independently of the passage scales. -/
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


section Width
open CarryImprovement
variable {r C₀ L₀ H W τ₀ : ℝ} {E J : Perturb.Arcs} {a : StripStep.Entry}

theorem narrow (h : PerturbArc.Central arc s (Window.U a) (Window.W a)
    τ₀ C₀ H W P (Window.z a) (Window.jet a) E J) (ht : τ ≤ τ₀) :
    PerturbArc.Central arc s (Window.U a) (Window.W a) τ C₀ H W P
      (Window.z a) (Window.jet a) E J := by
  refine ⟨?_,h.hg,h.upper,h.bound,h.error⟩
  intro i j
  let x := h.normal i j
  exact ⟨fun w hw => x.position w (hw.trans ht),fun w hw => x.shift w (hw.trans ht),
    fun w hw => x.location w (hw.trans ht),fun w hw => x.variation w (hw.trans ht),
    fun w hw => x.read w (hw.trans ht)⟩

theorem widths (arc : Nominal.Arcs d) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1) (L : ℝ) :
    ∃ H C₀ : ℝ, 1 ≤ H ∧ 1 ≤ C₀ ∧
      ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᶠ P : ℝ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
        ∃ k : Scale arc s L P, k.τ = τ ∧ k.C = C₀ ∧ k.H = H := by
  obtain ⟨A,⟨ρ,hρ,hg⟩,hA⟩ := ((gains d).and (eventually_ge_atTop (512:ℝ))).exists
  obtain ⟨τ₀,C,hτ₀,hC,hu⟩ := PerturbArc.uniform_comparison arc
  have ha := (constants (show 1 ≤ A by linarith)).2
  have hv : 3 ≤ shiftBound A := by unfold shiftBound;linarith
  let H := 7+7*shiftBound A
  obtain ⟨B,hB,hb⟩ := hu H (by unfold H;linarith)
  let D := 147456*(2*B+2)
  let W := max (10+10*D) (1200*roundConstant A)
  have hD : 1 ≤ D := by unfold D;linarith
  have hW : 10+10*D ≤ W := le_max_left _ _
  have hh : 1 ≤ H := by unfold H;linarith
  refine ⟨H,C,hh,hC,?_⟩
  have hw : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ≤ τ₀ :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hτ₀)
  filter_upwards [hw,self_mem_nhdsWithin] with τ ht hτ'
  have hτ : 0 < τ := hτ'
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
    le_max_right _ _,hps,hrate,?_⟩,rfl,rfl,rfl⟩
  intro x hx
  have hj : ‖Window.jet x‖ ≤ 1 := by
    have hr := StripStep.head_good hx
    rw [Prod.norm_def] at hr
    exact (max_le_iff.mp hr).1
  have hw := (max_le_iff.mp hx).2
  obtain ⟨E,J,h₁,h₂⟩ := hcoeff (Window.z x) (Window.jet x) (Window.U x) (Window.W x) hj
    (by linarith [abs_nonneg (Window.W x)]) (by linarith [abs_nonneg (Window.U x)])
  have hl := PerturbArc.low_weaken h₂ hgain.pos hv
  exact ⟨E,J,narrow h₁ ht,fun i j w hw => hl.wide i j w (hw.trans ht),hl.tight⟩

end Width

variable {H C₀ : ℝ} {seed : Switch.Seed} {k : Scale arc s L P}

/-- A scalar regular passage and the correct stable values at a single
observed visit. This requirement has no reference to the unknown
solution of the simultaneous matching problem. -/
def Individual (arc : Nominal.Arcs d) (L H C₀ τ : ℝ)
    (C : Frame (nominal m u₀)) (g : Global.Diff) (D : Regions M)
    (root : M) (z : Plan m) (p q : ℝ) (seed : Switch.Seed) : Prop :=
  ∀ i, Switch.magnitude s i seed ≤ 1 →
    let r := Switch.atLevel s seed i 0
    ∀ X : State, (∀ j, ‖X.DL j‖ ≤ z.κ-2*z.radius i) →
      (∀ j, ‖X.DR j‖ ≤ z.κ-2*z.radius i) → ∀ (j : Fin 3) (e : Fin 4) (E J : Perturb.Arcs),
      PerturbArc.Normal (arc j e) s (Window.U r) (Window.W r) C₀ τ
        (Angular.System.angles (Window.z r)) (Window.jet r) (E j e) (J j e) →
      let f := PerturbArc.family arc s (Window.U r) (Window.W r) E J
      ∃ G : Arguments → Ends, Estimate (s^4) τ (error s) f j e G ∧
        ∀ x w, Branch (s^4) τ j e w → AtVisit C g D root z X p q L H r i j e x w →
          G w = targetAt C g q z.t i x

theorem Individual.cells (h : Individual arc L k.H k.C k.τ C g D root z p q seed) :
    CellsOK k C g D root z p q seed := by
  intro i hi r X hL hR E J hN f _
  choose G hG hg using fun e j => h i hi X hL hR j e E J (hN.normal j e)
  exact ⟨G,fun i j => hG j i,fun i j => hg j i⟩

def SingleVisits (d : Switch.Data Δ) (b R δ : ℝ) (K : Set Concrete.V) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∃ arc : Nominal.Arcs d, ∀ H C₀ : ℝ, 1 ≤ H → 1 ≤ C₀ →
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᶠ s : ℝ in 𝓝[>] 0,
    ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0, ∃ l ∈ Ioo 0 σ,
    ∀ (m : Family d b R s σ l δ K) (u : Rect s)
      (C : Frame (nominal m u)) (S : ClockSeed m u) (F Q : Global.Diff → ℝ) (t : ℝ),
      0 < t → Values m u C S F Q t → ∀ z : Plan m, Shared z →
      z.κ = κ → z.v = κ/4 → z.t = s^4/512 → z.a = 12*s^4 → z.A = arc →
      ∀ c : Verified m u C, ∀ᶠ g : Global.Diff in 𝓝 (nominal m u),
      ∀ root ∈ (m.member u).regions.O, ∀ vs,
        OrbitList (g : M → M) (m.member u).regions root vs →
        Individual arc L H C₀ τ C g (m.member u).regions root z (F g) (Q g)
          (c.recentered.seed (s^4) S.β S.θ S.ratio g)

theorem SingleVisits.local_cells (h : SingleVisits d b R δ K) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1) :
    LocalCells d b R δ K := by
  intro L hL
  obtain ⟨arc,h₁⟩ := h L hL
  obtain ⟨H,C₀,hH,hC,h₂⟩ := widths arc hΔ hΔ' L
  obtain ⟨τ,hτ,ha⟩ := (h₂.and (h₁ H C₀ hH hC)).exists
  refine ⟨arc,?_⟩
  filter_upwards [hτ] with P hP
  filter_upwards [hP,ha] with s hk hs
  obtain ⟨k,hkτ,hkC,hkH⟩ := hk
  refine ⟨k,?_⟩
  filter_upwards [hs] with κ hκ
  have ht : 0 < s^4/512 := by have := k.fine.pos;positivity
  filter_upwards [hκ,uniform_fast R ht] with σ hσ hf
  obtain ⟨l,hl,hm⟩ := hσ
  refine ⟨l,hl,?_⟩
  intro m u C S F Q t ht v z hz hk hv he hw hu c
  filter_upwards [hm m u C S F Q t ht v z hz hk hv he hw hu c,hf m u C S F Q t v]
    with g hg hfg root hr vs ho
  refine ⟨by rw [he]; exact hfg root hr vs ho,?_⟩
  apply Individual.cells
  rw [hkτ,hkC,hkH]
  exact hg root hr vs ho

#print axioms widths
#print axioms Individual.cells
#print axioms SingleVisits.local_cells
end Closing.Fold.Perturb
