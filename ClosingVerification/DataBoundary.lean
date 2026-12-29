module

public import ClosingVerification.DataAdjust
public import ClosingVerification.DataEnds
public import ClosingVerification.DataShrink
public import ClosingVerification.PerturbRowsBudget
public import ClosingVerification.PerturbImplicitVisit
public import ClosingVerification.PassageNormalized

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

noncomputable section
open Filter Set Topology Function Metric
open scoped NNReal
namespace Closing.Fold.Perturb
open Angular Local Local.Escape Local.Escape.FilterData Mixed Center Global StripPeriodic Local.Split
open Nominal Nominal.Rows StripObserved StripDomain StripDomain.Functions Filtration Carry
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 110000
set_option backward.isDefEq.respectTransparency false

variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    {e : Extension a p C} {g : Global.Diff} {c : Verified a p C}
    {z : Plan a} {S : ClockSeed a p} {P Q : Global.Diff → ℝ}
    {B M W T D ω η γ A L κ ε : ℝ} {ν : ℝ≥0}

theorem supplied_of_boundary
    (h : Boundary a p C S g γ A L T ν)
    (hv : Prepared S g (P g) (Q g) γ A L D M ω η ν)
    (hs : 0 < s) (hs' : s ≤ 1/2) (hw : 1 ≤ W) (hB : Sizes s W B)
    (hm : need B ≤ M) (hD : 16*M ≤ D)
    (hω : 4*ω ≤ 1) (hε : 4*ω * margin W ≤ ε)
    (hκ : z.κ ≤ 12*s^4) (hκ' : z.κ ≤ 1) (hdr : z.κ * Functions.drift B ≤ ω)
    (hz : z.v = z.κ/4) (ht : z.t = s^4/512) (ha : z.a = 12*s^4)
    (ho : SmallRegion e g (axis (c.recentered.shift g)) W ω)
    (hid : ∀ i, IdentityAt e g (axis (c.recentered.shift g)) ((-S.β g)^(i+1))
      (S.θ g) (S.ratio g) (i+1) (level c S g i)) :
    Supplied e g S P Q c z W ε := by
  intro i hi X hx hy j
  obtain ⟨F,hF,hf,_⟩ := h.first.boundary (i+1)
  obtain ⟨G,hG,hg,_⟩ := h.second.boundary (i+1)
  let n : Functions e g := ⟨axis (c.recentered.shift g),(-S.β g)^(i+1),
    (P g)^(i+1),(Q g)^(i+1),z.t^(i+1),z.DR X i j.castSucc,z.DL X i j.succ,tip F,tip G⟩
  refine ⟨n,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro r x hx'
    have hp : n.Position (X.DR j.castSucc) (X.DL j.succ) (z.radius i) := ⟨rfl,rfl⟩
    have h₁ := (hy j.castSucc).trans (sub_le_self _ (by have := z.radius_pos i;positivity))
    have h₂ := (hx j.succ).trans (sub_le_self _ (by have := z.radius_pos i;positivity))
    have hi' : IdentityAt e g n.o n.h (S.θ g) (γ/S.β g) (i+1) r := by
      rw [←hv.ratio]; exact hid i
    have hβ := h.first.hb
    have hγ := h.second.hb
    have hβ' := h.first.stable.trans (by norm_num : (1:ℝ)/2 ≤ 1)
    have hγ' := h.second.stable.trans (by norm_num : (1:ℝ)/2 ≤ 1)
    have h₀ : n.h = (-S.β g)^(i+1) := rfl
    obtain ⟨hu,hw',hr,hq⟩ := level_size hs hs' (level_mass c S i hi) hi' h₀ hβ hγ
    have hh : |n.h| = (S.β g)^(i+1) := by rw [h₀,abs_pow,abs_neg,abs_of_pos hβ]
    have h₃ : 12*s^4 ≤ 1 := by
      have h₄ := pow_le_pow_left₀ hs.le hs' 4
      linarith
    have hr' : |z.radius i| ≤ z.κ := (z.radius_lt i).le
    obtain ⟨hs₁,hs₂⟩ := hp.drift hB hx' h₁ h₂ hr' hdr
    obtain ⟨ha₁,ha₂⟩ := hp.ends hB hi' hx' (h₁.trans hκ') (h₂.trans hκ') ho.aux hu hw'
      hβ hβ' hγ hγ' (by positivity) h₃ (radius_fit z hz ha hκ i)
      (by rw [hh]; linarith [pow_pos hβ (i+1)]) hq hm hD
      (hv.cap.trans (by norm_num))
    have hA := hf.normalized hF (by omega) hv.first ha₁
    have hL := hg.normalized hG (by omega) hv.second ha₂
    have hlocal : n.LocalBounds r x (4*ω) := adjusted hi' hβ hγ hr h₀
      (congrArg (fun u : ℝ => u^(i+1)) hv.entry)
      (congrArg (fun u : ℝ => u^(i+1)) hv.exit)
      (congrArg (fun u : ℝ => u^(i+1)) ht) rfl rfl hA hL hs₁ hs₂
    obtain ⟨h₅,h₆⟩ := total hi' hw hω hx' ho.origin
      (hh.le.trans (pow_le_one₀ hβ.le hβ')) ho.first ho.second hlocal
    exact ⟨⟨h₅.smooth,h₅.value.trans hε,h₅.first.trans hε,h₅.hess.trans hε⟩,
           ⟨h₆.smooth,h₆.value.trans hε,h₆.first.trans hε,h₆.hess.trans hε⟩⟩
  · intro root hx vs ho y hy
    obtain ⟨hP,hQ⟩ := h.identify hx ho hy hf hg
    dsimp only [n]
    rw [tip_eq,tip_eq]
    exact ⟨terminal_eval hP,terminal_eval hQ⟩

#print axioms supplied_of_boundary
end Closing.Fold.Perturb
