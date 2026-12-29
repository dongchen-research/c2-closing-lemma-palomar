module

public import ShiftLift
public import MovingMatch
public import OvalConverse

@[expose] public section
/-! Converse inclusion for the selected twelve starting equations at unit
clock, with the fourth binary label excluded. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing Closing.Angular
open Closing.ExplicitOval (r₁ r₂ πD data shape_point)
set_option linter.concreteInstances false
namespace Moving

theorem initial_solve {p : Tuple} {c u v : ℝ} {z : U}
    (h : Initial p c u v z) (hδ : p .del ≠ 0) (hν : p .nu ≠ 0)
    (hsl : Slopes p) (hc : 0 ≤ c) (hu : u^2+v^2=1)
    (hne : z 0 ≠ 1 ∨ z 1 ≠ 1) :
    ∃ (l : Label) (e : Digit),
      let q := point p l e (z 4) (z 5) (z 6-p .nu*u*z 1)
      inLift z = ContactShape.Z q u v ∧
      G₁ p l e (z 4) (z 5) (z 6-p .nu*u*z 1) = 0 ∧
      G₂ p l e (z 4) (z 5) (z 6-p .nu*u*z 1) = 0 := by
  have hn : (inLift z).x ≠ 1 ∨ (inLift z).y ≠ 1 := by
    change (z 0 : ℂ) ≠ 1 ∨ (z 1 : ℂ) ≠ 1
    exact_mod_cast hne
  obtain ⟨l,e,s,hs⟩ := contact_of_first p u v _ (initial_first h) hn
  have hs1 : |u| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg v])
  have hL : R p u v (inLift z) .L1 = 0 := h.first .L1 (by decide)
  have hK : R p u v (inLift z) .K1 = 0 := h.first .K1 (by decide)
  rw [hs] at hL hK
  obtain ⟨rfl,hG⟩ := solve_s _ _ _ _ _ _ _ _ _ hδ (hsl l e u hs1) hL hK
  let a := (z 4 : ℂ)
  let b := (z 5 : ℂ)
  let P : ℂ := z 6-p .nu*u*z 1
  let q := point p l e a b P
  have hq : inLift z = ContactShape.Z q u v := by
    change inLift z = shifted q u v 0 at hs
    rw [hs]; simp only [shifted,ContactShape.Z,liftD,liftV,add_zero]
  refine ⟨l,e,hq,hG,?_⟩
  have last : lastCombination p c (R p u v (inLift z)) = 0 := h.last
  rw [hq,last_value p l e a b P u v c hδ (by exact_mod_cast hu) hG] at last
  have hp : (1:ℂ)+(c:ℂ)*u^2 ≠ 0 := by
    have he : (1:ℝ)+c*u^2 ≠ 0 := by positivity
    exact_mod_cast he
  exact (mul_eq_zero.mp last).resolve_left (mul_ne_zero hν hp)

end Moving
namespace Matching
variable [des : Design] {p : Tuple} {g δ τ ρ : ℝ} (H : Matching p g δ τ ρ)
include H

theorem converse_shape (l : Label) (e : Digit) (u v a b P : ℝ)
    (h₁ : Moving.G₁ p l e a b P = 0) (h₂ : Moving.G₂ p l e a b P = 0) :
    let i := (labelEquiv l,digitEquiv e)
    ∃ y ∈ (data g δ).curve τ i,
      ExplicitOval.lift (des.C i.2) τ ρ δ u v (if i.1=1 then 1 else 0)
        (if i.1=2 then 1 else 0) a b P = (data g δ).point τ ρ u v i y := by
  have ha := H.dir₁ (labelEquiv l)
  have hb := H.dir₂ (labelEquiv l)
  have hi := H.pi (labelEquiv l)
  simp only [Equiv.symm_apply_apply] at ha hb hi
  simp only [Moving.G₁,Moving.G₂,Moving.B₁,Moving.B₂,H.digits,H.lam,H.g_eq,H.tau,hi,ha,hb] at h₁ h₂
  apply shape_point g δ τ ρ u v (labelEquiv l,digitEquiv e) a b P
  · unfold ExplicitOval.B₁ ExplicitOval.B₂
    exact_mod_cast h₁
  · unfold ExplicitOval.B₁
    exact_mod_cast h₂

omit H des in
theorem inLift_injective : Function.Injective Moving.inLift := by
  intro x y h
  have he (i : Fin 13) : (x i : ℂ) = y i := by
    have eq := congrArg (fun t => fromLift t (slotU i)) h
    fin_cases i <;> exact eq
  exact funext (fun i => Complex.ofReal_injective (he i))

theorem converse {c u v : ℝ} {z : U} (h : Moving.Initial p c u v z)
    (hδ : p .del ≠ 0) (hν : p .nu ≠ 0)
    (hsl : Moving.Slopes p) (hc : 0 ≤ c) (hu : u^2+v^2=1) (hne : z 0 ≠ 1 ∨ z 1 ≠ 1) :
    ∃ (i : Oval.Label) (y : Oval.Plane), y ∈ (data g δ).curve τ i ∧
      z = (data g δ).point τ ρ u v i y := by
  obtain ⟨l,e,he,h₁,h₂⟩ := Moving.initial_solve h hδ hν hsl hc hu hne
  let i := (labelEquiv l,digitEquiv e)
  let P := z 6 - ρ*u*z 1
  have hP : (z 6:ℂ)-p .nu*u*z 1 = (P:ℂ) := by simp [P,H.nu]
  rw [hP] at he h₁ h₂
  obtain ⟨y,hy,eq⟩ := H.converse_shape l e u v (z 4) (z 5) P h₁ h₂
  refine ⟨i,y,hy,?_⟩
  rw [←eq]
  apply inLift_injective
  have hh := congrArg liftD (H.embed_lift i u v (z 4) (z 5) P)
  simp only [i,Equiv.symm_apply_apply] at hh
  exact he.trans hh.symm

#print axioms converse
end Matching
end C2.Transfer
