module

public import MovingLift
public import ExplicitOval

@[expose] public section
/-! Identify the actual real plane parametrization with the 22 forms.
The projection entries remain free throughout this calculation. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing Closing.Angular
open Closing.ExplicitOval (r₁ r₂ πD lift data point_shape point_zero)
set_option linter.concreteInstances false
variable [des : Design]

structure Matching (p : Tuple) (g δ τ ρ : ℝ) : Prop where
  real : ∀ k, star (p k) = p k
  digits : ∀ e, digit p e = des.C (digitEquiv e)
  lam : p .lam = des.lam
  g_eq : p .g = g
  del : p .del = δ
  tau : p .tau = τ
  nu : p .nu = ρ

namespace Matching
variable {p : Tuple} {g δ τ ρ : ℝ} (H : Matching p g δ τ ρ)
include H

theorem cent (j : Fin 4) : digit p (digitEquiv.symm j) = des.C j := by
  rw [H.digits,Equiv.apply_symm_apply]

theorem dir₁ (i : Fin 3) : dirA p (labelEquiv.symm i) = r₁ des.lam i := by
  obtain ⟨l,rfl⟩ := labelEquiv.surjective i
  rw [Equiv.symm_apply_apply]
  cases l <;> simp [dirA,center,H.lam,r₁,labelEquiv]

theorem dir₂ (i : Fin 3) : dirB p (labelEquiv.symm i) = r₂ des.lam i := by
  obtain ⟨l,rfl⟩ := labelEquiv.surjective i
  rw [Equiv.symm_apply_apply]
  cases l <;> simp [dirB,center,H.lam,r₂,labelEquiv]

theorem pi (i : Fin 3) : piD p (labelEquiv.symm i) = πD g i := by
  obtain ⟨l,rfl⟩ := labelEquiv.surjective i
  rw [Equiv.symm_apply_apply]
  cases l <;> simp [piD,H.g_eq,πD,labelEquiv]

omit H des in
theorem lab_x (i : Fin 3) :
    (Lab (labelEquiv.symm i)).1 = ((if i=1 then 1 else 0 : ℝ) : ℂ) := by
  fin_cases i <;> norm_num [labelEquiv,Lab]

omit H des in
theorem lab_y (i : Fin 3) :
    (Lab (labelEquiv.symm i)).2.1 = ((if i=2 then 1 else 0 : ℝ) : ℂ) := by
  fin_cases i <;> norm_num [labelEquiv,Lab]

theorem embed_lift (i : Oval.Label) (u v a b P : ℝ) :
    embed (1,![u,v],lift (des.C i.2) τ ρ δ u v (if i.1=1 then 1 else 0)
      (if i.1=2 then 1 else 0) a b P) =
    liftV (Moving.point p (labelEquiv.symm i.1) (digitEquiv.symm i.2) a b P) 1 u v := by
  funext k
  cases k <;> simp [embed,writeSlots,liftV,Moving.point,contact,ExplicitOval.lift,H.cent,H.del,H.nu,lab_x,lab_y]
  all_goals split_ifs <;> simp

theorem lift_shape (i : Oval.Label) (a b P : ℝ)
    (h₁ : ExplicitOval.B₁ des.lam (des.C i.2) (r₁ des.lam i.1) a b +
      g*ExplicitOval.B₂ des.lam (des.C i.2) (r₂ des.lam i.1) a b +
      τ*πD g i.1*(1+(des.C i.2)^2)^2 - (1+(des.C i.2)^2)*P = 0)
    (h₂ : P^2 + τ*ExplicitOval.B₁ des.lam (des.C i.2) (r₁ des.lam i.1) a b -
      τ^2*(πD g i.1)^2*(1+(des.C i.2)^2)^2 = 0) :
    Moving.G₁ p (labelEquiv.symm i.1) (digitEquiv.symm i.2) a b P = 0 ∧
    Moving.G₂ p (labelEquiv.symm i.1) (digitEquiv.symm i.2) a b P = 0 := by
  simp only [Moving.G₁,Moving.G₂,Moving.B₁,Moving.B₂,H.cent,H.lam,H.g_eq,H.tau,H.pi,H.dir₁,H.dir₂]
  unfold ExplicitOval.B₁ ExplicitOval.B₂ at *
  constructor
  · exact_mod_cast h₁
  · exact_mod_cast h₂

theorem all_forms (hd : p .del ≠ 0) (i : Oval.Label) (u v : ℝ) (hu : u^2+v^2=1)
    (y : Oval.Plane) (hy : y ∈ (data g δ).curve τ i) (k : Form) :
    entry (inputQuadrics p (embed (1,![u,v],(data g δ).point τ ρ u v i y))) k = 0 := by
  obtain ⟨a,b,P,he,h₁,h₂⟩ := point_shape g δ τ ρ u v i y hy
  rw [he,H.embed_lift]
  obtain ⟨hg,hf⟩ := H.lift_shape i a b P h₁ h₂
  exact Moving.all_inputs _ _ _ _ _ _ hd hg hf _ _ (by exact_mod_cast hu) k

theorem projection_zero (hd : p .del ≠ 0) (i : Oval.Label) (u v : ℝ) (hu : u^2+v^2=1)
    (y : Oval.Plane) (hy : y ∈ (data g δ).curve τ i) :
    quadG p (embed (1,![u,v],(data g δ).point τ ρ u v i y)) = 0 := by
  funext r
  simp only [quadG,project,H.all_forms hd i u v hu y hy,mul_zero,Finset.sum_const_zero,Pi.zero_apply]

theorem real_zeros (D : System) (hB : D.B = realPolar p) (hd : p .del ≠ 0)
    (i : Oval.Label) (z : Direction) (y : Oval.Plane) (hy : y ∈ (data g δ).curve τ i) :
    D.G (1,z.val,(data g δ).point τ ρ (z.val 0) (z.val 1) i y) = 0 := by
  have h : z.val = ![z.val 0,z.val 1] := by funext j; fin_cases j <;> rfl
  rw [realPolar_G p D hB]
  have eq := H.projection_zero hd i _ _ z.property y hy
  rw [←h] at eq
  rw [eq]
  funext j; rfl

theorem atPoint_eq (i : Oval.Label) (z : Direction) :
    atPoint p i.1 i.2 z =
    (1,z.val,(data g δ).point τ ρ (z.val 0) (z.val 1) i (0,0)) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse realInput embed from realInput_embed)
  have e := embed_atPoint p H.real (labelEquiv.symm i.1,digitEquiv.symm i.2) z
  simp only [Equiv.apply_symm_apply] at e
  rw [e,point_zero]
  have h : z.val = ![z.val 0,z.val 1] := by funext j; fin_cases j <;> rfl
  conv_rhs => arg 1; arg 2; arg 1; rw [h]
  rw [H.embed_lift]
  simp only [contactPoint,Moving.point,contact,H.tau,H.cent,H.pi,H.dir₁,H.dir₂,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one]

theorem full_rank (r : ∀ (i : Oval.Label) (z : Direction), Function.Surjective
    ((realPolar p (1,z.val,(data g δ).point τ ρ (z.val 0) (z.val 1) i (0,0))).comp uAxis)) :
    FullRank p := by
  intro i j z
  rw [H.atPoint_eq (i,j)]
  exact r (i,j) z

#print axioms all_forms
#print axioms real_zeros
#print axioms atPoint_eq
#print axioms full_rank
end Matching
end C2.Transfer
