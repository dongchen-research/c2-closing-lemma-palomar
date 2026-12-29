module

public import ClosingVerification.TuningComparison
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FunProp

public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
/-! Smooth dependence of the solution of the three matching equations.
Only a neighborhood of the solved data must be regular. -/
noncomputable section
namespace Closing.LinkRound

open Filter Topology

section
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem variation {f : ℝ → E} {g : ℝ → F} {k : ℝ → G} {u : E} {v : F} {w : G} {x C : ℝ}
    (hf : HasDerivAt f u x) (hg : HasDerivAt g v x) (hk : HasDerivAt k w x)
    (h : ∀ᶠ t in 𝓝 x, dist (f t) (f x) ≤ C * dist (g t) (g x) + dist (k t) (k x)) :
    ‖u‖ ≤ C * ‖v‖ + ‖w‖ := by
  refine le_of_tendsto_of_tendsto hf.tendsto_slope.norm
    ((tendsto_const_nhds.mul hg.tendsto_slope.norm).add hk.tendsto_slope.norm) ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
  simp only [slope_def_module,norm_smul,← dist_eq_norm]
  linarith only [mul_le_mul_of_nonneg_left ht (norm_nonneg (t-x)⁻¹)]

private theorem injective_of_lower {f : E → E} {L : E →L[ℝ] E} {x : E} {C : ℝ}
    (hf : HasFDerivAt f L x) (h : ∀ᶠ y in 𝓝 x, dist y x ≤ C * dist (f y) (f x)) :
    Function.Injective L := by
  have hb (v : E) : ‖v‖ ≤ C * ‖L v‖ := by
    let g := fun t : ℝ => x + t • v
    have hg : HasDerivAt g v 0 := by
      simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
    have hz : g 0 = x := by simp [g]
    have hc : HasDerivAt (f ∘ g) (L v) 0 :=
      (show HasFDerivAt f L (g 0) by rw [hz]; exact hf).comp_hasDerivAt _ hg
    have hl : ∀ᶠ t in 𝓝 (0:ℝ), dist (g t) (g 0) ≤
        C * dist ((f ∘ g) t) ((f ∘ g) 0) + dist (0:ℝ) 0 := by
      simp only [Function.comp_apply,hz, dist_self,add_zero]
      exact (show Tendsto g (𝓝 0) (𝓝 x) by simpa only [hz] using hg.continuousAt.tendsto).eventually h
    simpa using variation hg hc (hasDerivAt_const (0:ℝ) (0:ℝ)) hl
  intro v w hvw
  have hst := hb (v-w)
  rw [map_sub,hvw,sub_self,norm_zero,mul_zero] at hst
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hst)

theorem local_right_inverse [FiniteDimensional ℝ E] {f : E → E} {x : E} {C : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (h : ∀ᶠ y in 𝓝 x, dist y x ≤ C * dist (f y) (f x)) :
    ∃ g : E → E, ContDiffAt ℝ 2 g (f x) ∧ g (f x) = x ∧
      ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
  let := FiniteDimensional.completeSpace ℝ E
  have hd := (hf.differentiableAt (by norm_num)).hasFDerivAt
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f x).toLinearMap
    (injective_of_lower hd h)).toContinuousLinearEquiv
  have he : HasFDerivAt f (e : E →L[ℝ] E) x := hd
  have hs := hf.hasStrictFDerivAt he (by norm_num)
  exact ⟨_,hf.to_localInverse he (by norm_num),hs.localInverse_apply_image,hs.eventually_right_inverse⟩

end

namespace Data
variable {S U A B : Type*}
  [NormedAddCommGroup S] [NormedAddCommGroup U] [NormedSpace ℝ S] [NormedSpace ℝ U]
  [MetricSpace A] [MetricSpace B]

def Solves (d : Data S U A B) (z : Triple S U) (x : Inside S U) :=
  x ∈ d.domain z ∧ d.H z x = x

/-- A single-valued choice on each solved branch. -/
def solution (d : Data S U A B) (z : Triple S U) : Inside S U := by
  classical
  exact if h : ∃ x, d.Solves z x then h.choose else 0

variable {d : Data S U A B} {z t : Triple S U} {x y : Inside S U}

theorem Bounds.solution_eq (h : d.Bounds) (hx : d.Solves z x) : d.solution z = x := by
  have he : ∃ y, d.Solves z y := ⟨x,hx⟩
  rw [solution,dite_eq_left he]
  exact (h.rows z).unique he.choose_spec.1 hx.1 he.choose_spec.2 hx.2

def residualMap (d : Data S U A B) (v : Triple S U × Inside S U) :=
  (v.1, v.2 - d.H v.1 v.2)

def tube (d : Data S U A B) : Set (Triple S U × Inside S U) :=
  {v | v.2 ∈ d.domain v.1}

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem Bounds.lower (h : d.Bounds) (hx : d.Solves z x) (hy : y ∈ d.domain t) :
    dist (t,y) (z,x) ≤ 32 * dist (d.residualMap (t,y)) (d.residualMap (z,x)) := by
  let M := max (dist t z) (dist y (d.H t y))
  have hz : dist t z ≤ M := le_max_left _ _
  have hr : dist y (d.H t y) ≤ M := le_max_right _ _
  have hp (i : Fin 3) : dist (y i) (x i) ≤ M +
      (25/16 * dist (arg t y i.castSucc).1 (arg z x i.castSucc).1 +
        1/64 * (dist y x + dist t z)) := by
    have hi : dist (y i) (d.H t y i) ≤ M := by
      apply le_trans _ hr
      rw [dist_eq_norm,dist_eq_norm]
      exact norm_le_pi_norm (y - d.H t y) i
    have hh := h.row hy hx.1 i
    rw [hx.2] at hh
    exact (dist_triangle _ _ _).trans (add_le_add hi hh)
  have h₀ := hp 0
  have h₁ := hp 1
  have h₂ := hp 2
  change dist _ _ ≤ M + (25/16 * dist t.1 z.1 + _) at h₀
  change dist _ _ ≤ M + (25/16 * dist (y 0).1 (x 0).1 + _) at h₁
  change dist _ _ ≤ M + (25/16 * dist (y 1).1 (x 1).1 + _) at h₂
  have h₃ : dist y x ≤ 20 * M + dist y x / 8 := by
    have hM := dist_nonneg.trans hz
    have hm (p q : Triple S U) : dist p.1 q.1 ≤ dist p q := by
      conv_rhs => rw [Prod.dist_eq]
      exact le_max_left _ _
    conv_lhs => rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
    intro i
    rw [Pi.sub_apply,← dist_eq_norm]
    have hxy := dist_nonneg (x := y) (y := x)
    fin_cases i <;> norm_num <;> linarith [hm t z, hm (y 0) (x 0), hm (y 1) (x 1)]
  rw [residualMap,residualMap,hx.2,sub_self,Prod.dist_eq]
  conv_rhs => rw [Prod.dist_eq,dist_zero_right,← dist_eq_norm]
  change max (dist t z) (dist y x) ≤ 32 * M
  rw [max_le_iff]
  constructor <;> linarith [dist_nonneg (x := t) (y := z)]

variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ U]

/-- In finite dimensions the weighted estimates make the derivative of the
residual map invertible. Boundary solutions are C² near any interior solve. -/
theorem Bounds.smooth_solution (h : d.Bounds) (hx : d.Solves z x)
    (hi : d.tube ∈ 𝓝 (z,x)) (hf : ContDiffAt ℝ 2 d.residualMap (z,x)) :
    ContDiffAt ℝ 2 d.solution z ∧ ∀ᶠ t in 𝓝 z, d.Solves t (d.solution t) := by
  have hb : ∀ᶠ v in 𝓝 (z,x), dist v (z,x) ≤
      32 * dist (d.residualMap v) (d.residualMap (z,x)) := by
    filter_upwards [hi] with v hv
    exact h.lower hx hv
  obtain ⟨g,hg,he,hr⟩ := local_right_inverse hf hb
  have hz : d.residualMap (z,x) = (z,0) := by simp [residualMap,hx.2]
  rw [hz] at hg he hr
  let a : Triple S U → Triple S U × Inside S U := fun t => (t,0)
  have ha : ContDiffAt ℝ 2 a z := contDiffAt_id.prodMk contDiffAt_const
  have hc : ContDiffAt ℝ 2 (g ∘ a) z := hg.comp z ha
  have ht : Tendsto (g ∘ a) (𝓝 z) (𝓝 (z,x)) := by
    rw [← he]
    exact hc.continuousAt.tendsto
  have hw : ∀ᶠ t in 𝓝 z, d.Solves t (g (a t)).2 := by
    filter_upwards [ht.eventually hi,ha.continuousAt.tendsto.eventually hr] with t hm hh
    have hh₁ : (g (a t)).1 = t := congrArg Prod.fst hh
    have hh₂ : (g (a t)).2 - d.H (g (a t)).1 (g (a t)).2 = 0 := congrArg Prod.snd hh
    change (g (a t)).2 ∈ d.domain (g (a t)).1 at hm
    rw [hh₁] at hh₂ hm
    exact ⟨hm,(sub_eq_zero.mp hh₂).symm⟩
  have heq : d.solution =ᶠ[𝓝 z] fun t => (g (a t)).2 := hw.mono (fun _ ht' => h.solution_eq ht')
  refine ⟨hc.snd.congr_of_eventuallyEq heq,?_⟩
  filter_upwards [hw,heq] with t ht' he'
  rw [he']
  exact ht'

#print axioms Bounds.smooth_solution
end Data
end Closing.LinkRound

