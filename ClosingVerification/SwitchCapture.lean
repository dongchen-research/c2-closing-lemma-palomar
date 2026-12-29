module

public import ClosingVerification.SwitchAux

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Simultaneous identification of all auxiliary variables, including
their common centering for all levels and both end paths. -/
noncomputable section
open Filter Set Topology Function Metric
open scoped NNReal ContDiff Manifold
namespace Closing.StripDomain
open Angular Local Local.Escape Local.Escape.FilterData Mixed Center Global
open StripPeriodic Local.Split StripOrbit Filtration Carry
set_option maxHeartbeats 1300000
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    {e : Extension a p C} {g : Global.Diff}

def Captures (e : Extension a p C) (g : Global.Diff) : Prop :=
  ∀ root ∈ (a.member p).regions.O, ∀ vs,
    OrbitList (g : M → M) (a.member p).regions root vs →
    ∀ i x v, Retained (g : M → M) (a.member p).regions i root x v →
      ∃ z : Model, prep z = pPath C g x v.1 ∧ C.read g z = qPath C g x v v.2 ∧
        Match e g (traceP C g x v.1) (traceQ C g x v v.2)
          (StripGate.mixedInput C g (s^4) z) (extract (prep z) (C.read g z))

theorem capture (hP : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g))) (c : Solution a p C) :
    ∃ (e : Extension a p C) (w : Center.Result d (nominal a p) e.scalar),
    w.shift = c.recentered.shift ∧ w.J = c.recentered.J ∧
    ∀ᶠ g in 𝓝 (nominal a p), w.μ g = c.recentered.μ g ∧ Captures e g := by
  obtain ⟨e,L,_,he⟩ := covers a p C hP
  obtain ⟨w,hs,hj,hm⟩ := e.same_center c
  refine ⟨e,w,hs,hj,?_⟩
  filter_upwards [he,e.solves,hm] with g hg hsol hμ
  refine ⟨hμ,?_⟩
  intro root hx vs ho i x v hv
  obtain ⟨z,_,hz,hp,hq,ha,_⟩ := hg _ (on_switch hx ho hv)
  have hP' : prep z = pPath C g x v.1 := hp
  have hQ' : C.read g z = qPath C g x v v.2 := by rw [q_terminal,← ha,hq]
  refine ⟨z,hP',hQ',?_⟩
  rw [traceP,traceQ,← hP',← hQ']
  exact e.match_switch hsol.1 hz

abbrev Unknown := Angular.V × Aux
def unscale (e : Extension a p C) (g : Global.Diff) (o : Angular.V) (h : ℝ) (u : Unknown) :
    Unknown := (o + h • u.1,e.aux g (o,0) + h • u.2)

def scaled (e : Extension a p C) (g : Global.Diff) (o : Angular.V) (h : ℝ)
    (x : Angular.V) (y : Aux) : Unknown :=
  (h⁻¹ • (x-o),h⁻¹ • (y-e.aux g (o,0)))

theorem scale_exact (o : Angular.V) {h : ℝ} (hh : h ≠ 0) (x : Angular.V) (y : Aux) :
    unscale e g o h (scaled e g o h x y) = (x,y) := by
  simp only [unscale,scaled,smul_inv_smul₀ hh]
  exact Prod.ext (by dsimp; abel) (by dsimp; abel)

theorem Captures.scales (hw : Captures e g) {root : M} (hx : root ∈ (a.member p).regions.O)
    {vs : List Visit} (ho : OrbitList (g : M → M) (a.member p).regions root vs)
    {i : ℕ} {x : M} {v : Visit} (hv : Retained (g : M → M) (a.member p).regions i root x v)
    (o : Angular.V) {h : ℝ} (hh : h ≠ 0) :
    ∃ u : Unknown, let z := unscale e g o h u
    Match e g (traceP C g x v.1) (traceQ C g x v v.2) z.1 z.2 := by
  obtain ⟨z,_,_,hz⟩ := hw root hx vs ho i x v hv
  refine ⟨scaled e g o h (StripGate.mixedInput C g (s^4) z) (extract (prep z) (C.read g z)),?_⟩
  rw [scale_exact o hh]
  exact hz

#print axioms capture
#print axioms Captures.scales
end Closing.StripDomain
