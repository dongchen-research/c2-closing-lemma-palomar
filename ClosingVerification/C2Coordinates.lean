module

public import ClosingVerification.C2Chart

@[expose] public section
/-! Control of the value and the first 2 derivatives in local coordinates. -/
noncomputable section
open Filter Set Function Topology
open scoped ContDiff
namespace Closing.Charts
open Global Center
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def domain (c d : Chart) (g : M → M) : Set X :=
  {z | z ∈ c.target ∧ g (c.symm z) ∈ d.source}

def coord (c d : Chart) (g : M → M) : X → X := d ∘ g ∘ c.symm

def Covers (C : Set Chart) : Prop := ∀ x : M, ∃ c ∈ C, x ∈ c.source

variable {P : Type} [TopologicalSpace P]

/-- Joint control in every pair of charts of the chosen covering. -/
def InCharts (C : Set Chart) (h : P → M → M) : Prop :=
  ∀ c ∈ C, ∀ d ∈ C, ∀ b : P × X, b.2 ∈ domain c d (h b.1) →
    (∀ᶠ z : P × X in 𝓝 b, z.2 ∈ domain c d (h z.1)) ∧
    Joint (fun p => coord c d (h p)) b

structure RadialFamily (h : P → M → M) : Prop where
  reg : ∀ p, Regular 2 (h p)
  val : Continuous fun z : P × M => h z.1 z.2
  jets : Continuous fun z : P × M =>
    (fderiv ℝ (radial (h z.1)) (embed z.2),
     fderiv ℝ (fderiv ℝ (radial (h z.1))) (embed z.2))

theorem embed_cont : Continuous embed :=
  (continuous_fst.subtypeVal).prodMk continuous_snd.subtypeVal

variable {c d : Chart} {g : M → M} {h : P → M → M} {C : Set Chart}

theorem open_domain (c d : Chart) (hg : Continuous g) : IsOpen (domain c d g) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz,hz'⟩
  exact inter_mem (c.open_target.mem_nhds hz)
    ((hg.continuousAt.comp (c.continuousAt_symm hz)) (d.open_source.mem_nhds hz'))

theorem domain_near (hc : Continuous fun z : P × M => h z.1 z.2)
    {b : P × X} (hb : b.2 ∈ domain c d (h b.1)) :
    ∀ᶠ z : P × X in 𝓝 b, z.2 ∈ domain c d (h z.1) := by
  have he : ContinuousAt (fun z : P × X => (z.1,c.symm z.2)) b :=
    continuousAt_fst.prodMk_nhds ((c.continuousAt_symm hb.1).comp continuousAt_snd)
  exact (continuousAt_snd.eventually (c.open_target.eventually_mem hb.1)).and
    ((hc.continuousAt.comp he).eventually (d.open_source.eventually_mem hb.2))

theorem coord_smooth {z : X} {n : WithTop ℕ∞}
    (hr : Regular n g) (hb : z ∈ domain c d g) (hn : n ≤ ∞) :
    ContDiffAt ℝ n (coord c d g) z := by
  have h₁ := (c.bwd z hb.1).of_le hn
  have h₂ := (hr (c.symm z)).comp (f := embed ∘ c.symm) z h₁
  have he : radial g ∘ (embed ∘ c.symm) = embed ∘ g ∘ c.symm := by
    funext w
    exact radial_embed g _
  rw [he] at h₂
  have h₃ := ((d.fwd _ hb.2).of_le hn).comp (f := embed ∘ g ∘ c.symm) z h₂
  simpa only [coord,comp_def,Local.retract_embed] using h₃

theorem RadialFamily.inCharts (hh : RadialFamily h) (C : Set Chart) : InCharts C h := by
  intro c _ d _ b hb
  refine ⟨domain_near hh.val hb,?_⟩
  have hi : Joint (fun _ : P => embed ∘ c.symm) b :=
    Joint.const ((c.bwd _ hb.1).of_le (by decide))
  have he : ContinuousAt (fun z : P × X => (z.1,c.symm z.2)) b :=
    continuousAt_fst.prodMk_nhds ((c.continuousAt_symm hb.1).comp continuousAt_snd)
  have hj := hh.jets.continuousAt.comp he
  have hr : Along (fun p => radial (h p)) (fun z : P × X => embed (c.symm z.2)) b := by
    refine ⟨Eventually.of_forall (fun z => hh.reg z.1 _),?_,hj.fst,hj.snd⟩
    simp only [radial_embed]
    exact embed_cont.continuousAt.comp (hh.val.continuousAt.comp he)
  have hv : Joint (fun p => embed ∘ h p ∘ c.symm) b := by
    simpa only [comp_def,radial_embed] using hi.post hr
  have ho : Joint (fun _ : P => (d : M → X) ∘ Local.retract)
      (b.1,embed (h b.1 (c.symm b.2))) := Joint.const ((d.fwd _ hb.2).of_le (by decide))
  simpa only [coord,comp_def,Local.retract_embed] using hv.comp ho

end Closing.Charts
