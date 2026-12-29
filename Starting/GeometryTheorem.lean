module

public import Starting.Homogeneous

@[expose] public section
/-! Parts (1) and (2) of Proposition 2.2 for one and the same system. -/
open Filter Topology
noncomputable section
namespace Starting
open Concrete Quadrics Infinity Geometry Oval Homogeneous

structure Geometric (Δ τ ρ : ℝ) (F : Concrete.V → Out) : Prop where
  homogeneous : ∀ r : ℝ, ∀ s, F (r • s) = r^2 • F s
  bounds : ∃ C : ℝ, 0 < C ∧ ∀ s, F s = 0 → Bound C s ∧ (s ≠ 0 → Strict C s)
  ovals : ∀ i : Label, Properties Δ τ i
  lift_cont : ∀ z : Z, ∀ i : Label, Continuous (param τ ρ z i)
  disjoint : ∀ z : Z, ∀ i j : Label, ∀ y y' : Plane,
    param τ ρ z i y = param τ ρ z j y' → i = j ∧ y = y'
  values : ∀ z : Z, ∀ i : Label, ∀ y : Plane, readings i y (param τ ρ z i y)
  independent : ∀ r s : ℝ, (∀ w : Concrete.U,
    r * (w 0/8 + w 1/2) + s * ((3*w 0 + 7*w 1)/8) = 0) → r = 0 ∧ s = 0
  exact_fiber : ∀ z : Z, ‖z‖ = 1 → ∀ w : Concrete.U, F (1,z,w) = 0 ↔
    ∃ i : Label, ∃ y ∈ component τ i, w = param τ ρ z i y
  rank : ∀ z : Z, ‖z‖ = 1 → ∀ w : Concrete.U, F (1,z,w) = 0 →
    Function.Surjective (fderiv ℝ (fun W => F (1,z,W)) w)

theorem geometric_for_small {Δ τ ρ : ℝ} (hΔ : 0 < Δ) (hτ : 0 < τ)
    (ht : τ ≤ 1/1073741824) (hsmall : τ ≤ Δ^2/8388608)
    (hr : 0 < ρ) (hr' : ρ ≤ 1/128) :
    ∃ c L : ℝ, 0 ≤ c ∧ c ≤ ρ ∧ 0 < L ∧ Geometric Δ τ ρ (system ρ τ c 150 L) := by
  obtain ⟨t,d,e,L,C,hT,_,_,hL,hc,hb,_⟩ := construction ρ τ 150 hr hr'
    hτ.le (by linarith) le_rfl
  have hs := mul_nonneg hr.le (inv_nonneg.mpr (zero_le_one.trans hT))
  have hs' := mul_le_of_le_one_right hr.le (inv_le_one_of_one_le₀ hT)
  have he := equivalent ρ τ 150 t d e L hr
  refine ⟨ρ*t⁻¹,L,hs,hs',hL,scale _ _ _ _ _,⟨C,hc,fun s h => hb s ((he s).mp h)⟩,
    twelve_ovals hΔ hτ ht hsmall,param_cont τ ρ,
    fun z _ _ _ _ => param_inj τ ρ z,fun z i y => observations τ ρ (z 0) (z 1) i y,?_,?_,
    fun z hz w => Homogeneous.rank _ _ _ _ _ z w hz hτ ht hr hr' hs hs' le_rfl⟩
  · intro r s h
    have h₀ := h (EuclideanSpace.single 0 1)
    have h₁ := h (EuclideanSpace.single 1 1)
    norm_num at h₀ h₁
    constructor <;> linarith
  · intro z hz w
    have hu : (entries z w).u^2 + (entries z w).v^2 = 1 := by
      simpa [Fin.sum_univ_two,hz,entries] using (EuclideanSpace.real_norm_sq_eq z).symm
    rw [he,modified_iff ρ τ 150 t d e L hr z w hz,
      component_iff (entries z w) hu hτ ht hr hr' hs hs' le_rfl]
    constructor
    · rintro ⟨i,y,hy,heq⟩
      exact ⟨i,y,hy,(pack_entries z w).symm.trans (congrArg pack heq)⟩
    · rintro ⟨i,y,hy,rfl⟩
      exact ⟨i,y,hy,entries_param τ ρ z i y⟩

theorem proposition_2_2_parts_1_2 {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ τ ρ c L : ℝ, 0 < τ ∧ 0 < ρ ∧ Geometric Δ τ ρ (system ρ τ c 150 L) := by
  let τ := min (1/1073741824) (Δ^2/8388608)
  have hp : 0 < τ := by unfold τ; positivity
  have hr : (0:ℝ) < 1/128 := by norm_num
  obtain ⟨c,L,_,_,_,h⟩ := geometric_for_small hΔ hp (min_le_left _ _) (min_le_right _ _) hr le_rfl
  exact ⟨τ,1/128,c,L,hp,hr,h⟩

#print axioms proposition_2_2_parts_1_2
end Starting
