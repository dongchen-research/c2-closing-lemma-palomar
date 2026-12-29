module

public import ClosingVerification.ClockVisitEstimates

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Both oriented boundary problems agree on every retained visit, with
one pair of equations and one pair of smooth solutions at each length. -/
noncomputable section
namespace Closing.StripPeriodic
open Filter Topology Set Filtration Carry StripGate StripOrbit Global Local Local.Split
open Mixed Angular StripDomain Saddle
open scoped NNReal
set_option maxHeartbeats 1800000
variable {Δ b R s σ l δ t : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s}
    {C : Frame (nominal a p)} {z : Fold.ClockSeed a p}
    {P Q : Global.Diff → ℝ}

def traceP {f : Global.Diff} (C : Frame f) (g : Global.Diff) (x : M) (i : ℕ) :=
  atP (pPath C g x i)
def traceQ {f : Global.Diff} (C : Frame f) (g : Global.Diff) (x : M) (v : Visit) (i : ℕ) :=
  atQ (qPath C g x v i)

structure Boundary (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s)
    (C : Frame (nominal a p)) (z : Fold.ClockSeed a p) (g : Global.Diff)
    (γ A B T : ℝ) (η : ℝ≥0) where
  G : VP → VP
  J : VQ → VQ
  first : BoxForm G (LinearIsometryEquiv.refl ℝ ℝ) (z.β g) A (2*l) (2*σ) T η
  second : BoxForm J (rotation (z.θ g)) γ B (2*l) (2*σ) T η
  follows : ∀ root ∈ (a.member p).regions.O, ∀ vs,
    OrbitList (g : M → M) (a.member p).regions root vs →
    ∀ i x v, Retained (g : M → M) (a.member p).regions i root x v →
    let u := traceP C g x
    let w := traceQ C g x v
    (∀ j ≤ v.1, ‖u j‖ ≤ T) ∧ (∀ j ≤ v.2, ‖w j‖ ≤ T) ∧
    (∀ j < v.1, u (j+1) = G (u j)) ∧ (∀ j < v.2, w (j+1) = J (w j))

theorem Values.boundary (h : Values a p C z P Q t) :
    ∃ (γ A B : Global.Diff → ℝ) (T₀ : ℝ),
      γ (nominal a p) = b ∧ A (nominal a p) = b/s^4 ∧ B (nominal a p) = b/s^4 ∧
      ContinuousAt γ (nominal a p) ∧ ContinuousAt A (nominal a p) ∧ ContinuousAt B (nominal a p) ∧
      (∀ g, z.ratio g = γ g / z.β g ∧ P g = z.β g / A g ∧ Q g = z.β g / B g) ∧
      ∀ T ≥ T₀, ∀ η : ℝ≥0, 0 < η → (1:ℝ)/2+2*η < 1 →
        ∀ᶠ g in 𝓝 (nominal a p), Nonempty (Boundary a p C z g (γ g) (A g) (B g) T η) := by
  obtain ⟨w,γ,A,B,H,ε,hγ,hA,hB,cγ,cA,cB,he,hb,hv,ha⟩ := h.prepared
  refine ⟨γ,A,B,max 1 (size H),hγ,hA,hB,cγ,cA,cB,he,?_⟩
  intro T hT η hη hg
  filter_upwards [hb T η (zero_lt_one.trans_le ((le_max_left _ _).trans hT)) hη hg,hv,ha]
    with g hsteps hbnd har
  obtain ⟨G,J,hag,⟨U⟩,⟨V⟩⟩ := hsteps
  rw [a.contraction,a.transverse] at U V
  refine ⟨⟨G,J,U,V,?_⟩⟩
  intro root hx vs ho i x v hret
  have hvi := hbnd root hx vs ho i x v hret
  obtain ⟨hp,hq,_⟩ := stays (har root hx vs ho) hret
  have ht : size H ≤ T := (le_max_right _ _).trans hT
  refine ⟨fun j hj => (sizeP (hvi.p j hj)).trans ht,fun j hj => (sizeQ (hvi.q j hj)).trans ht,?_,?_⟩
  · intro j hj
    unfold traceP
    rw [(hp j hj).2,hag.p _ (hp j hj).1]
  · intro j hj
    unfold traceQ
    rw [(hq j hj).2,hag.q _ (hq j hj).1]

theorem Boundary.identify {g : Global.Diff} {γ A B T : ℝ} {η : ℝ≥0}
    (h : Boundary a p C z g γ A B T η)
    {root : M} (hx : root ∈ (a.member p).regions.O) {vs : List Visit}
    (ho : OrbitList (g : M → M) (a.member p).regions root vs)
    {i : ℕ} {x : M} {v : Visit}
    (hv : Retained (g : M → M) (a.member p).regions i root x v)
    {F : VP → Saddle.Path v.1 (ℝ × Y) (ℝ × Clock × Y)}
    {L : VQ → Saddle.Path v.2 (Concrete.Z × Y) (ℝ × ℝ × Y)}
    (hf : h.first.Solves F) (hl : h.second.Solves L) :
    let u := traceP C g x
    let w := traceQ C g x v
    F ((u 0).1,(u v.1).2) = (fun j => u j.val) ∧
    L ((w 0).1,(w v.2).2) = (fun j => w j.val) := by
  obtain ⟨hp,hq,hp',hq'⟩ := h.follows root hx vs ho i x v hv
  exact ⟨hf.actual _ hp hp',hl.actual _ hq hq'⟩

#print axioms Values.boundary
#print axioms Boundary.identify
end Closing.StripPeriodic
