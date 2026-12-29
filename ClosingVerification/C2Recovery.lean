module

public import ClosingVerification.C2Coordinates

@[expose] public section
/-! Recover radial derivatives from coordinate derivatives on any covering. -/
noncomputable section
open Filter Set Function Topology
open scoped ContDiff
namespace Closing.Charts
open Global Center
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {P : Type} [TopologicalSpace P] {C : Set Chart} {h : P → M → M}

private theorem joint_congr {f g : P → A → A} {b : P × A}
    (hf : Joint f b) (he : ∀ᶠ z : P × A in 𝓝 b, f z.1 z.2 = g z.1 z.2) :
    Joint g b := by
  have h : ∀ᶠ z : P × A in 𝓝 b, f z.1 =ᶠ[𝓝 z.2] g z.1 := by
    filter_upwards [eventually_eventually_nhds.mpr he] with z hz
    have hc : ContinuousAt (fun y => (z.1,y)) z.2 := continuousAt_const.prodMk_nhds continuousAt_id
    exact hc.eventually hz
  exact ⟨(hf.smooth.and h).mono (fun _ hz => hz.1.congr_of_eventuallyEq hz.2.symm),
    hf.value.congr he,
    hf.first.congr (h.mono fun _ hx => hx.fderiv_eq),
    hf.second.congr (h.mono fun _ hx => (hx.fderiv (𝕜 := ℝ)).fderiv_eq)⟩

theorem InCharts.joint_radial (hh : InCharts C h) (hc : Covers C) (p : P) (x : M) :
    Joint (fun q => radial (h q)) (p,embed x) := by
  obtain ⟨c,hc',hx⟩ := hc x
  obtain ⟨d,hd',hy⟩ := hc (h p x)
  let a : A → X := (c : M → X) ∘ Local.retract
  have ha : a (embed x) = c x := by simp [a]
  have he : c.symm (a (embed x)) = x := by rw [ha]; exact c.left_inv hx
  have hb : a (embed x) ∈ domain c d (h p) := by
    refine ⟨ha.symm ▸ c.map_source hx,?_⟩
    rw [he]
    exact hy
  obtain ⟨hnear,hj⟩ := hh c hc' d hd' (p,a (embed x)) hb
  have ha' : Joint (fun _ : P => a) (p,embed x) :=
    Joint.const ((c.fwd x hx).of_le (by decide))
  have hi : Joint (fun q => coord c d (h q) ∘ a) (p,embed x) := ha'.comp hj
  have ht : coord c d (h p) (a (embed x)) ∈ d.target := d.map_source hb.2
  have ho : Joint (fun _ : P => embed ∘ d.symm) (p,coord c d (h p) (a (embed x))) :=
    Joint.const ((d.bwd _ ht).of_le (by decide))
  apply joint_congr (hi.comp ho)
  have hn : ContinuousAt (fun z : P × A => (z.1,a z.2)) (p,embed x) :=
    continuousAt_fst.prodMk_nhds ha'.value
  have hrt : ContinuousAt (fun z : P × A => Local.retract z.2) (p,embed x) :=
    (Local.retract_cont x).comp (f := Prod.snd) (x := (p,embed x)) continuousAt_snd
  have hsrc : ∀ᶠ z : P × A in 𝓝 (p,embed x), Local.retract z.2 ∈ c.source := by
    apply hrt.eventually
    exact c.open_source.eventually_mem (by simpa using hx)
  filter_upwards [hn.eventually hnear,hsrc] with z hz hcz
  change embed (d.symm (d (h z.1 (c.symm (a z.2))))) = embed (h z.1 (Local.retract z.2))
  have hdz : h z.1 (c.symm (a z.2)) ∈ d.source := hz.2
  rw [d.left_inv hdz]
  exact congrArg (embed ∘ h z.1) (c.left_inv hcz)

theorem InCharts.radialFamily (hh : InCharts C h) (hc : Covers C) : RadialFamily h := by
  have he : Continuous (fun z : P × M => (z.1,embed z.2)) :=
    continuous_fst.prodMk (embed_cont.comp continuous_snd)
  refine ⟨fun p x => (hh.joint_radial hc p x).smooth.self_of_nhds,?_,?_⟩
  · have h' : Continuous (fun z : P × M => embed (h z.1 z.2)) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      have ht := (hh.joint_radial hc z.1 z.2).value.comp (x := z) he.continuousAt
      simpa only [comp_def,radial_embed] using ht
    have h₁ : Continuous (fun z : P × M => (h z.1 z.2).1) :=
      (continuous_induced_rng (f := Subtype.val) (g := fun z : P × M => (h z.1 z.2).1)).mpr h'.fst
    have h₂ : Continuous (fun z : P × M => (h z.1 z.2).2) :=
      (continuous_induced_rng (f := Subtype.val) (g := fun z : P × M => (h z.1 z.2).2)).mpr h'.snd
    exact h₁.prodMk h₂
  · apply continuous_iff_continuousAt.mpr
    intro z
    have hj := hh.joint_radial hc z.1 z.2
    exact (hj.first.comp (x := z) (f := fun w : P × M => (w.1,embed w.2)) he.continuousAt).prodMk_nhds (hj.second.comp (x := z) (f := fun w : P × M => (w.1,embed w.2)) he.continuousAt)

#print axioms InCharts.radialFamily
end Closing.Charts
