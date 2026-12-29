module

public import ClosingVerification.LinkAdvance
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Hessian estimates in the joint variables. The unscaled matching
graph has first derivative at most 6. Differentiating its residual
equation twice costs the same inverse bound of 32 as in the value problem. -/
noncomputable section
namespace Closing.LinkRound

open Filter Topology

section
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def second (f : E → F) (x : E) := fderiv ℝ (fderiv ℝ f) x

variable {f : F → G} {g : E → F} {x : E}

theorem second_comp (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    second (f ∘ g) x v w = fderiv ℝ f (g x) (second g x v w) +
      second f (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  have he : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x] fun y => ((fderiv ℝ f ∘ g) y).comp (fderiv ℝ g y) := by
    filter_upwards [hg.eventually (by simp),hg.continuousAt.tendsto.eventually
        (hf.eventually (by simp))] with y hy ht
    exact fderiv_comp y (ht.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hd' := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hh := ((hd.comp x (hg.differentiableAt (by norm_num)).hasFDerivAt).clm_comp hd')
  unfold second
  rw [he.fderiv_eq,hh.fderiv]
  rfl

theorem norm_second (f : F → G) (y v w : F) :
    ‖second f y v w‖ ≤ ‖second f y‖ * ‖v‖ * ‖w‖ :=
  ((second f y v).le_opNorm w).trans (mul_le_mul_of_nonneg_right
    ((second f y).le_opNorm v) (by positivity))

theorem norm_second_comp (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) :
    ‖second (f ∘ g) x‖ ≤ ‖fderiv ℝ f (g x)‖ * ‖second g x‖ +
      ‖second f (g x)‖ * ‖fderiv ℝ g x‖^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [second_comp hf hg]
  apply (norm_add_le _ _).trans
  have ha := ((fderiv ℝ f (g x)).le_opNorm (second g x v w)).trans
    (mul_le_mul_of_nonneg_left (norm_second g x v w) (norm_nonneg _))
  have hb := (norm_second f (g x) (fderiv ℝ g x v) (fderiv ℝ g x w)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ((fderiv ℝ g x).le_opNorm v) (by positivity))
      ((fderiv ℝ g x).le_opNorm w) (by positivity) (by positivity))
  exact (add_le_add ha hb).trans_eq (by ring)

theorem second_linear (L : E →L[ℝ] F) (x : E) : second L x = 0 := by
  simp [second,show fderiv ℝ L = fun _ => L from funext (fun _ => L.fderiv)]

private theorem lower_deriv {P : F → F} {y : F}
    (hp : ContDiffAt ℝ 2 P y) (hl : ∀ᶠ t in 𝓝 y, dist t y ≤ 32 * dist (P t) (P y))
    (v : F) : ‖v‖ ≤ 32 * ‖fderiv ℝ P y v‖ := by
  let a := fun t : ℝ => y + t • v
  have ha : HasDerivAt a v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hz : a 0 = y := by simp [a]
  have hc := (hp.differentiableAt (by norm_num)).hasFDerivAt
  have hd : HasDerivAt (P ∘ a) (fderiv ℝ P y v) 0 :=
    (show HasFDerivAt P (fderiv ℝ P y) (a 0) by rw [hz]; exact hc).comp_hasDerivAt _ ha
  have he : ∀ᶠ t in 𝓝 (0:ℝ), dist (a t) (a 0) ≤
      32 * dist ((P ∘ a) t) ((P ∘ a) 0) + dist (0:ℝ) 0 := by
    simp only [Function.comp_apply,hz, dist_self,add_zero]
    exact (show Tendsto a (𝓝 0) (𝓝 y) by simpa only [hz] using ha.continuousAt.tendsto).eventually hl
  simpa using variation ha hd (hasDerivAt_const (0:ℝ) (0:ℝ)) he

theorem implicit_second {P : F → F} {L : E →L[ℝ] F}
    (hp : ContDiffAt ℝ 2 P (g x)) (hg : ContDiffAt ℝ 2 g x)
    (hl : ∀ᶠ y in 𝓝 (g x), dist y (g x) ≤ 32 * dist (P y) (P (g x)))
    (he : P ∘ g =ᶠ[𝓝 x] L) :
    ‖second g x‖ ≤ 32 * ‖second P (g x)‖ * ‖fderiv ℝ g x‖^2 := by
  have hz : second (P ∘ g) x = 0 := (he.fderiv.fderiv_eq).trans (second_linear L x)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have hh := second_comp hp hg v w
  rw [hz] at hh
  have hd := eq_neg_of_add_eq_zero_left hh.symm
  apply (lower_deriv hp hl _).trans
  rw [hd,norm_neg]
  have hb := (norm_second P (g x) (fderiv ℝ g x v) (fderiv ℝ g x w)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ((fderiv ℝ g x).le_opNorm v) (by positivity))
      ((fderiv ℝ g x).le_opNorm w) (by positivity) (by positivity))
  exact (mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 32 by norm_num)).trans_eq (by ring)

end

namespace Data

variable {S U A B : Type*}
  [NormedAddCommGroup S] [NormedAddCommGroup U] [NormedSpace ℝ S] [NormedSpace ℝ U]
  [MetricSpace A] [MetricSpace B]
  {d : Data S U A B} {z : Triple S U}

def graph (d : Data S U A B) (z : Triple S U) := (z,d.solution z)

theorem Bounds.norm_graph (h : d.Bounds) (hs : ∀ᶠ t in 𝓝 z, d.Solves t (d.solution t)) :
    ‖fderiv ℝ d.graph z‖ ≤ 6 := by
  have hz := hs.self_of_nhds
  apply norm_fderiv_le_of_lip' ℝ (by norm_num)
  filter_upwards [hs] with t ht
  rw [← dist_eq_norm,← dist_eq_norm,graph,graph,Prod.dist_eq]
  exact max_le (by linarith [dist_nonneg (x := t) (y := z)]) (h.boundary ht.1 hz.1 ht.2 hz.2)

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem Bounds.dist_terminal {p q : Triple S U × Inside S U}
    (h : d.Bounds) (hp : p ∈ d.tube) (hq : q ∈ d.tube) :
    dist (Function.uncurry d.terminal p) (Function.uncurry d.terminal q) ≤ 2 * dist p q := by
  have hm : dist (arg p.1 p.2 3) (arg q.1 q.2 3) ≤ dist p q := by
    rw [Prod.dist_eq]
    exact arg_le _ _ _ _ _
  have ha := hm
  rw [Prod.dist_eq,max_le_iff] at ha
  change p.2 ∈ d.domain p.1 at hp
  change q.2 ∈ d.domain q.1 at hq
  exact (h.old 3 _ (hp.1 3) _ (hq.1 3)).1.trans (by linarith [ha.1,dist_nonneg (x := p) (y := q)])

theorem Bounds.norm_terminal {p : Triple S U × Inside S U}
    (h : d.Bounds) (hi : d.tube ∈ 𝓝 p) :
    ‖fderiv ℝ (Function.uncurry d.terminal) p‖ ≤ 2 := by
  apply norm_fderiv_le_of_lip' ℝ (by norm_num)
  filter_upwards [hi] with q hq
  rw [← dist_eq_norm,← dist_eq_norm]
  exact h.dist_terminal hq (mem_of_mem_nhds hi)

variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ U]

theorem Bounds.second_output (h : d.Bounds) (hs : d.Solves z (d.solution z))
    (hi : d.tube ∈ 𝓝 (d.graph z)) (hf : ContDiffAt ℝ 2 d.residualMap (d.graph z))
    (hg : ContDiffAt ℝ 2 (Function.uncurry d.terminal) (d.graph z)) :
    ‖second d.output z‖ ≤
      2304 * ‖second d.residualMap (d.graph z)‖ +
        36 * ‖second (Function.uncurry d.terminal) (d.graph z)‖ := by
  obtain ⟨hs',ht⟩ := h.smooth_solution hs hi hf
  have hc : ContDiffAt ℝ 2 d.graph z := contDiffAt_id.prodMk hs'
  have hl : ∀ᶠ p in 𝓝 (d.graph z), dist p (d.graph z) ≤
      32 * dist (d.residualMap p) (d.residualMap (d.graph z)) := by
    filter_upwards [hi] with p hp
    exact h.lower hs hp
  let L := ContinuousLinearMap.inl ℝ (Triple S U) (Inside S U)
  have he : d.residualMap ∘ d.graph =ᶠ[𝓝 z] L := by
    filter_upwards [ht] with t hh
    change (t,d.solution t - d.H t (d.solution t)) = (t,0)
    rw [hh.2,sub_self]
  have hb := implicit_second hf hc hl he
  have hk : ‖fderiv ℝ d.graph z‖ ^ 2 ≤ 6 ^ 2 :=
    pow_le_pow_left₀ (by positivity) (h.norm_graph ht) _
  have h₁ := hb.trans (mul_le_mul_of_nonneg_left hk (by positivity))
  have h₂ := mul_le_mul (h.norm_terminal hi) h₁ (by positivity) (by norm_num)
  have h₃ := mul_le_mul_of_nonneg_left hk
    (norm_nonneg (second (Function.uncurry d.terminal) (d.graph z)))
  exact (norm_second_comp hg hc).trans ((add_le_add h₂ h₃).trans_eq (by ring))

#print axioms Bounds.second_output
end Data
end Closing.LinkRound
