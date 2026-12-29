module

public import ClosingVerification.CenterImplicit
public import ClosingVerification.CenterLinear

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The common translation of all visits in Section 7. No differentiability
in the perturbation variable is assumed. Only the two spatial derivatives
and the joint continuity of the jets at the nominal origin are used. -/
noncomputable section
open Function Set Filter Topology
namespace Closing.Center
open Angular Switch

def D (f : V → Y) := fderiv ℝ f
def DD (f : V → Y) := fderiv ℝ (D f)
variable {Δ : ℝ} {d : Data Δ}

theorem D_nominal (d : Data Δ) : D d.system.G = d.system.polarCLM := by
  ext1 x
  exact (d.system.derivative d.symm x).fderiv

theorem DD_nominal (d : Data Δ) (x : V) : DD d.system.G x = d.system.polarCLM := by
  rw [DD,D_nominal]
  exact d.system.polarCLM.hasFDerivAt.fderiv

variable {P : Type} [TopologicalSpace P] {p : P} {f : P → V → Y}

structure Family (d : Data Δ) (p : P) (f : P → V → Y) : Prop where
  nominal : f p =ᶠ[𝓝 0] d.system.G
  value : ContinuousAt (fun z : P × V => f z.1 z.2) (p,0)
  first : ContinuousAt (fun z : P × V => D (f z.1) z.2) (p,0)
  second : ContinuousAt (fun z : P × V => DD (f z.1) z.2) (p,0)
  regular : ∀ᶠ z : P × V in 𝓝 (p,0),
    DifferentiableAt ℝ (f z.1) z.2 ∧ DifferentiableAt ℝ (D (f z.1)) z.2

structure Result (d : Data Δ) (p : P) (f : P → V → Y) where
  shift : P → U
  μ : P → Y
  J : P → Lin
  at_zero : shift p = 0 ∧ μ p = 0 ∧ J p = 0
  cont : ContinuousAt shift p ∧ ContinuousAt μ p ∧ ContinuousAt J p
  value : ∀ q, f q (axis (shift q)) = μ q
  center : ∀ᶠ q in 𝓝 p, D (f q) (axis (shift q)) = jmap d (J q)
  bound : ∀ᶠ q in 𝓝 p, ‖shift q‖ ≤ 2 * ‖project d (D (f q) 0)‖

theorem Family.D_zero (h : Family d p f) : D (f p) 0 = 0 := by
  rw [show D (f p) 0 = D d.system.G 0 from h.nominal.fderiv_eq, D_nominal, map_zero]

theorem Family.DD_zero (h : Family d p f) : DD (f p) 0 = d.system.polarCLM := by
  have he : D (f p) =ᶠ[𝓝 0] D d.system.G := h.nominal.fderiv
  exact (he.fderiv_eq).trans (DD_nominal d 0)

theorem Family.recenter (h : Family d p f) : Nonempty (Result d p f) := by
  let F (q : P) (x : U) := x - project d (D (f q) (axis x))
  let L (z : P × U) : U →L[ℝ] U :=
    ContinuousLinearMap.id ℝ U - (project d).comp ((DD (f z.1) (axis z.2)).comp axis)
  have hcont : ContinuousAt (fun z : P × U => (z.1,axis z.2)) (p,0) := by fun_prop
  have he : Tendsto (fun z : P × U => (z.1,axis z.2)) (𝓝 (p,0)) (𝓝 (p,0)) := by
    simpa using hcont.tendsto
  have hv : ContinuousAt (fun z : P × U => DD (f z.1) (axis z.2)) (p,0) := by
    simpa [ContinuousAt,Function.comp_def] using h.second.tendsto.comp he
  have hL : ContinuousAt L (p,0) :=
    continuousAt_const.sub (continuousAt_const.clm_comp (hv.clm_comp continuousAt_const))
  have hL₀ : L (p,0) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change x - project d (DD (f p) (axis 0) (axis x)) = 0
    rw [map_zero,h.DD_zero,project_polar,sub_self]
  have hd : ∀ᶠ z : P × U in 𝓝 (p,0), DifferentiableAt ℝ (F z.1) z.2 ∧
      ‖fderiv ℝ (F z.1) z.2‖ ≤ 1/2 := by
    have hl : ∀ᶠ z in 𝓝 (p,0), ‖L z‖ < 1/2 :=
      hL.norm.eventually (gt_mem_nhds (by norm_num [hL₀]))
    filter_upwards [he.eventually h.regular,hl] with z hz hl'
    have hh : HasFDerivAt (F z.1) (L z) z.2 :=
      (hasFDerivAt_id z.2).sub
        ((project d).hasFDerivAt.comp z.2 (hz.2.hasFDerivAt.comp z.2 axis.hasFDerivAt))
    exact ⟨hh.differentiableAt,by rw [hh.fderiv]; exact hl'.le⟩
  have hf : F p 0 = 0 := by simp [F,h.D_zero]
  have hc : ContinuousAt (fun q => F q 0) p := by
    simp only [F,map_zero]
    exact continuousAt_const.sub ((project d).continuous.continuousAt.comp
      (h.first.comp (f := fun q => (q,(0 : V))) (by fun_prop)))
  obtain ⟨u,hu,hcu,hfix⟩ := local_fixed F hf hc hd
  let μ (q : P) := f q (axis (u q))
  let J (q : P) := residual d (D (f q) (axis (u q)))
  have hct : ContinuousAt (fun q => (q,axis (u q))) p :=
    continuousAt_id.prodMk_nhds (axis.continuous.continuousAt.comp hcu)
  have hcov : Tendsto (fun q => (q,axis (u q))) (𝓝 p) (𝓝 (p,0)) := by
    simpa [hu] using hct.tendsto
  have hμ : ContinuousAt μ p := by
    simpa [ContinuousAt,μ,Function.comp_def,hu] using h.value.tendsto.comp hcov
  have hJ : ContinuousAt J p := by
    have hj : ContinuousAt (fun q => D (f q) (axis (u q))) p := by
      simpa [ContinuousAt,Function.comp_def,hu] using h.first.tendsto.comp hcov
    exact (residual d).continuous.continuousAt.comp hj
  refine ⟨⟨u,μ,J,⟨hu,?_,?_⟩,⟨hcu,hμ,hJ⟩,fun _ => rfl,?_,?_⟩⟩
  · simp [μ,hu,h.nominal.self_of_nhds,System.G]
  · simp [J,hu,h.D_zero]
  · filter_upwards [hfix] with q hq
    apply of_project_zero
    exact sub_eq_self.mp hq.1
  · filter_upwards [hfix] with q hq
    simpa [F] using hq.2

#print axioms Family.recenter
end Closing.Center

