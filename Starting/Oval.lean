module

public import Starting.Rays
public import Mathlib.Topology.Compactification.OnePoint.Sphere

@[expose] public section
/-! The reduced fiber is a regular level set homeomorphic to the circle. -/
open Filter Topology
open scoped ContDiff
noncomputable section
namespace Starting.Oval
open Quadrics

abbrev Plane := ℝ × ℝ
abbrev Circle := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
def fiber (d : Kind) (C τ : ℝ) := {y : Plane | curve d C τ y = 0}

theorem smooth_curve (d : Kind) (C τ : ℝ) : ContDiff ℝ ∞ (curve d C τ) := by
  have h : curve d C τ = fun y => (α d)^2*y.1^4 - y.2*J d C τ y.1 y.2 :=
    funext fun y => quartic_factor d C τ y.1 y.2
  rw [h]
  unfold J K
  fun_prop

theorem compact_fiber (d : Kind) {C τ Δ : ℝ}
    (hsize : ∀ y ∈ fiber d C τ, |y.1|+|y.2| < Δ) : IsCompact (fiber d C τ) := by
  have hclosed : IsClosed (fiber d C τ) :=
    isClosed_eq (smooth_curve d C τ).continuous continuous_const
  apply (isCompact_closedBall (0 : Plane) Δ).of_isClosed_subset hclosed
  intro y hy
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  constructor <;> linarith [hsize y hy, abs_nonneg y.1, abs_nonneg y.2]

theorem from_ray (d : Kind) {C τ : ℝ} (hc : Center C) (hτ : 0 < τ) (R : ℝ → ℝ)
    (hr : ∀ x, 0 < R x ∧ curve d C τ (R x*x,R x*C) = 0)
    {y : Plane} (hy : y ∈ fiber d C τ) (hs : 0 < C*y.2) :
    ∃ x, (R x*x,R x*C) = y := by
  let r := y.2 / C
  have hn := (simple_center hc).1
  have hp : 0 < r := by
    rcases mul_pos_iff.mp hs with h|h
    · exact div_pos h.2 h.1
    · exact div_pos_of_neg_of_neg h.2 h.1
  let x := y.1 / r
  have he : (r*x,r*C) = y := Prod.ext (mul_div_cancel₀ _ hp.ne') (div_mul_cancel₀ _ hn)
  have hrr : R x = r := (ray_unique d hc hτ x).unique (hr x) ⟨hp, by rw [he]; exact hy⟩
  exact ⟨x, by rw [hrr]; exact he⟩

theorem circle (d : Kind) {C τ Δ : ℝ} (hc : Center C) (hτ : 0 < τ)
    (hsize : ∀ y ∈ fiber d C τ, |y.1|+|y.2| < Δ)
    (hsign : ∀ y ∈ fiber d C τ, y = 0 ∨ 0 < C*y.2) :
    Nonempty (Circle ≃ₜ fiber d C τ) := by
  have : CompactSpace (fiber d C τ) := isCompact_iff_compactSpace.mp (compact_fiber d hsize)
  obtain ⟨R,hR,h⟩ := smooth_radius d hc hτ
  let o : fiber d C τ := ⟨(0,0), (unique_contact d C τ 0).mpr rfl⟩
  let W := {y : fiber d C τ // y.val.2 ≠ 0}
  have hn := (simple_center hc).1
  let g : ℝ → W := fun x => ⟨⟨(R x*x,R x*C), (h x).2.1⟩, mul_ne_zero (h x).1.ne' hn⟩
  let v : W → ℝ := fun y => y.val.val.1 * C / y.val.val.2
  have hv : Continuous v := by
    have hv₀ : Continuous (fun y : W => y.val.val) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact (hv₀.fst.mul continuous_const).div hv₀.snd (fun y => y.property)
  have hg : Continuous g := by
    have hr := hR.continuous
    unfold g
    fun_prop
  have hi : Function.LeftInverse v g := by
    intro x
    change R x * x * C / (R x * C) = x
    rw [div_eq_iff (mul_ne_zero (h x).1.ne' hn)]
    ring
  let G : ℝ → fiber d C τ := Subtype.val ∘ g
  have he : IsEmbedding G := IsEmbedding.subtypeVal.comp (hi.isEmbedding hv hg)
  have hrange : Set.range G = {o}ᶜ := by
    ext y
    change (∃ x, G x = y) ↔ y ≠ o
    constructor
    · rintro ⟨x,rfl⟩ hgo
      exact (g x).property (congrArg (fun p : fiber d C τ => p.val.2) hgo)
    · intro hy
      have hs := (hsign y.val y.property).resolve_left (fun h0 => hy (Subtype.ext h0))
      obtain ⟨x,hx⟩ := from_ray d hc hτ R (fun x => ⟨(h x).1,(h x).2.1⟩) y.property hs
      exact ⟨x,Subtype.ext hx⟩
  let e : OnePoint ℝ ≃ₜ Circle := onePointEquivSphereOfFinrankEq (by simp)
  exact ⟨e.symm.trans (OnePoint.equivOfIsEmbeddingOfRangeEq o G he hrange)⟩

private theorem nonzero_of_path {F : Plane → ℝ} {γ : ℝ → Plane} {r k : ℝ}
    (hf : ContDiff ℝ ∞ F) (hγ : DifferentiableAt ℝ γ r)
    (hd : HasDerivAt (fun x => F (γ x)) k r) (hk : k ≠ 0) :
    fderiv ℝ F (γ r) ≠ 0 := by
  have he := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hγ.hasDerivAt
  intro hz
  apply hk
  rw [hd.unique he,hz]
  rfl

theorem regular (d : Kind) {C τ : ℝ} (hc : Center C) (hτ : 0 < τ)
    (y : Plane) (hy : y ∈ fiber d C τ) (hs : y = 0 ∨ 0 < C*y.2) :
    fderiv ℝ (curve d C τ) y ≠ 0 := by
  rcases hs with rfl|hs
  · let γ (x : ℝ) : Plane := (0,x)
    have hj : DifferentiableAt ℝ (J d C τ 0) 0 := by unfold J K; fun_prop
    have hd : HasDerivAt (fun x => curve d C τ (γ x)) (-(J d C τ 0 0)) 0 := by
      have he (x : ℝ) : curve d C τ (γ x) = -(x * J d C τ 0 x) := by
        change reduced d C τ (A₁ d C 0 x) (A₂ d C 0 x) = _
        rw [quartic_factor]
        ring
      simp_rw [he]
      simpa [Pi.mul_def] using! ((hasDerivAt_id' (0:ℝ)).mul hj.hasDerivAt).neg
    exact nonzero_of_path (γ := γ) (smooth_curve d C τ) (by unfold γ; fun_prop) hd
      (neg_ne_zero.mpr (J_origin_ne d hc hτ.ne'))
  · obtain ⟨R,_,h⟩ := smooth_radius d hc hτ
    obtain ⟨x,hx⟩ := from_ray d hc hτ R (fun x => ⟨(h x).1,(h x).2.1⟩) hy hs
    obtain ⟨k,hk,hd⟩ := (h x).2.2
    rw [← hx]
    exact nonzero_of_path (γ := fun r => (r*x,r*C)) (smooth_curve d C τ)
      (by fun_prop) hd hk.ne'

#print axioms regular
#print axioms circle
end Starting.Oval
