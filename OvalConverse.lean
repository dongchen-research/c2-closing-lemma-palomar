module

public import ExplicitOval

@[expose] public section
noncomputable section
namespace Closing.ExplicitOval
open DigitsReal Quadrics
set_option linter.concreteInstances false
variable [des : Design]

theorem coordinates (d : Fin 3) (C a b : ℝ) :
    ∃ t H, A₁ des.lam ell d C t H = a ∧ A₂ des.lam ell d C t H = b := by
  let x := (a+lam*b)/width d.castSucc
  let t := (x-C)/ell
  let H := (lam*a+b-width d.succ*x)/ell
  have hw := (width_pos d.castSucc).ne'
  have hL := ell_pos.ne'
  have hq : x * width d.castSucc = a+lam*b := div_mul_cancel₀ _ hw
  have ht : C + ell*t = x := by rw [show ell*t = x-C from mul_div_cancel₀ _ hL]; ring
  have hm : ell*H = lam*a+b-width d.succ*x := mul_div_cancel₀ _ hL
  let A := A₁ des.lam ell d C t H
  let B := A₂ des.lam ell d C t H
  have hf : A+lam*B = a+lam*b := by
    unfold A B A₁ A₂
    rw [ht,hm]
    linear_combination x*(directions d).1 + (lam*a+b-width d.succ*x)*inverse.1 + hq
  have hg : lam*A+B = lam*a+b := by
    unfold A B A₁ A₂
    rw [ht,hm]
    linear_combination x*(directions d).2 + (lam*a+b-width d.succ*x)*inverse.2
  have hlam : lam^2 - 1 ≠ 0 := by
    unfold lam
    nlinarith [lam_inv.1]
  refine ⟨t,H,?_,?_⟩
  · change A = a
    apply mul_left_cancel₀ hlam
    linear_combination lam*hg - hf
  · change B = b
    apply mul_left_cancel₀ hlam
    linear_combination lam*hf - hg

omit des in
theorem converse_aux (s b τ π C P : ℝ) (h₁ : s+τ*π*(1+C^2)^2 - (1+C^2)*P = 0)
    (h₂ : P^2+τ*b-τ^2*π^2*(1+C^2)^2=0) :
    s^2 + τ*(1+C^2)^2*(b+2*π*s) = 0 ∧ P = s / (1+C^2) + τ*π*(1+C^2) := by
  constructor
  · linear_combination (s+τ*π*(1+C^2)^2+(1+C^2)*P)*h₁ + (1+C^2)^2*h₂
  · have hn : 0 < 1+C^2 := by positivity
    rw [← sub_eq_iff_eq_add,eq_div_iff hn.ne']
    linear_combination -h₁

theorem shape_point (g δ τ ρ u v : ℝ) (i : Oval.Label) (a b P : ℝ)
    (h₁ : B₁ des.lam (des.C i.2) (r₁ des.lam i.1) a b +
      g*B₂ des.lam (des.C i.2) (r₂ des.lam i.1) a b +
      τ*πD g i.1*(1+(des.C i.2)^2)^2 - (1+(des.C i.2)^2)*P = 0)
    (h₂ : P^2 + τ*B₁ des.lam (des.C i.2) (r₁ des.lam i.1) a b -
      τ^2*(πD g i.1)^2*(1+(des.C i.2)^2)^2 = 0) :
    ∃ y ∈ (data g δ).curve τ i,
      lift (des.C i.2) τ ρ δ u v (if i.1=1 then 1 else 0) (if i.1=2 then 1 else 0) a b P =
      (data g δ).point τ ρ u v i y := by
  obtain ⟨t,H,ha,hb⟩ := coordinates i.1 (des.C i.2) a b
  obtain ⟨hc,hp⟩ := converse_aux _ _ _ _ _ _ h₁ h₂
  refine ⟨(t,H),?_,?_⟩
  · change Φ des.lam ell g τ i.1 (des.C i.2) t H = 0
    unfold Φ
    rw [ha,hb]
    exact hc
  · change _ = raw des.lam ell (des.C i.2) g δ τ ρ u v i.1 (t,H)
    dsimp only [raw]
    rw [ha,hb,hp]
    rfl

#print axioms shape_point
end Closing.ExplicitOval
