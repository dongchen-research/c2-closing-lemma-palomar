module

public import ClosingVerification.Twelve
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! The real parametrization of the moving plane equations of Section 9. -/
noncomputable section
namespace Closing.ExplicitOval
open DigitsReal Quadrics
open scoped ContDiff
set_option linter.concreteInstances false

def r₁ (l : ℝ) : Fin 3 → ℝ := ![1,(1+l)⁻¹,0]
def r₂ (l : ℝ) : Fin 3 → ℝ := ![0,(1+l)⁻¹,1]
def πD (g : ℝ) : Fin 3 → ℝ := ![-(2:ℝ)⁻¹,-(2*(1+g))⁻¹,0]

def v₁ (l : ℝ) := l⁻¹ / ((l⁻¹)^2-1)
def v₂ (l : ℝ) := -1 / ((l⁻¹)^2-1)
def A₁ (l L : ℝ) (d : Fin 3) (C t H : ℝ) :=
  (C+L*t)*r₁ l d + L*H*v₁ l
def A₂ (l L : ℝ) (d : Fin 3) (C t H : ℝ) :=
  (C+L*t)*r₂ l d + L*H*v₂ l

def B₁ (l C r a b : ℝ) := a^2+l*a*b-2*C*a+r*C^2
def B₂ (l C s a b : ℝ) := b^2+l*a*b-2*C*b+s*C^2
def S (l g : ℝ) (d : Fin 3) (C a b : ℝ) :=
  B₁ l C (r₁ l d) a b + g*B₂ l C (r₂ l d) a b
def W (l g : ℝ) (d : Fin 3) (C a b : ℝ) :=
  B₁ l C (r₁ l d) a b + 2*πD g d*S l g d C a b
def Pval (l g τ : ℝ) (d : Fin 3) (C a b : ℝ) :=
  S l g d C a b / (1+C^2) + τ*πD g d*(1+C^2)
def Φ (l L g τ : ℝ) (d : Fin 3) (C t H : ℝ) :=
  let a := A₁ l L d C t H
  let b := A₂ l L d C t H
  S l g d C a b ^ 2 + τ*(1+C^2)^2*W l g d C a b

def lift (C _τ ρ δ u v x y a b P : ℝ) : Lifted :=
  ![x,y,C-δ*u*x,C^2+δ*u*x,a,b,P+ρ*u*y,u*x+v*(C+C^2),u*C,u*C^2,u*a,u*b,u*P]

def raw (l L C g δ τ ρ u v : ℝ) (d : Fin 3) (y : Oval.Plane) : Lifted :=
  let a := A₁ l L d C y.1 y.2
  let b := A₂ l L d C y.1 y.2
  lift C τ ρ δ u v (if d=1 then 1 else 0) (if d=2 then 1 else 0) a b (Pval l g τ d C a b)

theorem fixed (l : ℝ) (hl : 0 < l) (d : Fin 3) :
    (r₁ l d)^2+l*r₁ l d*r₂ l d = r₁ l d ∧
    (r₂ l d)^2+l*r₁ l d*r₂ l d = r₂ l d := by
  have h : 0 < 1+l := by positivity
  fin_cases d <;> norm_num [r₁,r₂] <;> field_simp <;> ring

theorem S_zero (l g : ℝ) (hl : 0 < l) (d : Fin 3) (C : ℝ) :
    S l g d C (C*r₁ l d) (C*r₂ l d) = 0 := by
  unfold S B₁ B₂
  linear_combination C^2*(fixed l hl d).1 + g*C^2*(fixed l hl d).2

def δ₁ (l L : ℝ) (d : Fin 3) :=
  L*(2*r₁ l d*v₁ l+l*(r₁ l d*v₂ l+r₂ l d*v₁ l)-2*v₁ l)
def δ₂ (l L : ℝ) (d : Fin 3) :=
  L*(2*r₂ l d*v₂ l+l*(r₁ l d*v₂ l+r₂ l d*v₁ l)-2*v₂ l)
def α (l L g : ℝ) (d : Fin 3) := L^2*(r₁ l d+g*r₂ l d)
def D (l L g : ℝ) (d : Fin 3) := δ₁ l L d+g*δ₂ l L d
def σ (l L g : ℝ) (d : Fin 3) := -(δ₁ l L d+2*πD g d*D l L g d)
def γ (l L g : ℝ) (d : Fin 3) := (α l L g d)^2 / σ l L g d

variable [des : Design]

theorem ell_pos : 0 < ell := by
  have h : 0 < Analytic.Digits.scale des.params := des.nearby.scale
  unfold Analytic.Digits.scale at h
  rw [des.center_eq] at h
  exact h

theorem directions (d : Fin 3) :
    r₁ des.lam d+lam*r₂ des.lam d = width d.castSucc ∧
    lam*r₁ des.lam d+r₂ des.lam d = width d.succ := by
  have hl := lam_pos
  have h : 0 < 1+des.lam := by positivity
  fin_cases d
  · change 1 + des.lam⁻¹*0 = 1 ∧ des.lam⁻¹*1+0 = des.lam⁻¹
    simp
  · change (1+des.lam)⁻¹+des.lam⁻¹*(1+des.lam)⁻¹ = des.lam⁻¹ ∧
      des.lam⁻¹*(1+des.lam)⁻¹+(1+des.lam)⁻¹ = des.lam⁻¹
    constructor <;> field_simp <;> ring
  · change 0 + des.lam⁻¹*1 = des.lam⁻¹ ∧ des.lam⁻¹*0 + 1 = 1
    simp

theorem inverse :
    v₁ des.lam + lam*v₂ des.lam = 0 ∧ lam*v₁ des.lam + v₂ des.lam = 1 := by
  have h : 0 < (des.lam⁻¹)^2 - 1 := by nlinarith [lam_inv.1]
  unfold v₁ v₂ lam
  constructor
  · ring
  · rw [← mul_div_assoc, ← add_div]
    apply (div_eq_iff h.ne').mpr
    ring

theorem readings (d : Fin 3) (e : Fin 4) (t H : ℝ) :
    let a := A₁ des.lam ell d (des.C e) t H
    let b := A₂ des.lam ell d (des.C e) t H
    M₁ a b + mid * width d.castSucc = width d.castSucc * (digit e+t) ∧
    M₂ a b + mid * width d.succ = width d.succ * (digit e+t)+H := by
  have h := ell_pos
  have hd : digit e = (des.C e-des.C 0)/ell := digit_formula e
  dsimp only [M₁,M₂,A₁,A₂,mid]
  rw [hd]
  constructor
  · field_simp
    linear_combination (des.C e + ell*t)*(directions d).1 + ell*H*inverse.1
  · field_simp
    linear_combination (des.C e + ell*t)*(directions d).2 + ell*H*inverse.2

set_option maxHeartbeats 800000 in
@[instance_reducible] def data (g δ : ℝ) : OvalData where
  point τ ρ u v i y := raw des.lam ell (des.C i.2) g δ τ ρ u v i.1 y
  curve τ i := {y | Φ des.lam ell g τ i.1 (des.C i.2) y.1 y.2 = 0}
  gamma := γ des.lam ell g
  observations τ ρ u v i y := ⟨rfl,rfl,readings i.1 i.2 y.1 y.2⟩
  regular τ ρ i := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j <;> simp [raw,lift,A₁,A₂,Pval,S,B₁,B₂,-mul_ite,-ite_mul] <;> fun_prop (disch := positivity)

theorem point_zero (g δ τ ρ u v : ℝ) (i : Oval.Label) :
    (data g δ).point τ ρ u v i (0,0) =
      lift (des.C i.2) τ ρ δ u v (if i.1=1 then 1 else 0) (if i.1=2 then 1 else 0)
        (des.C i.2*r₁ des.lam i.1) (des.C i.2*r₂ des.lam i.1)
        (τ*πD g i.1*(1+(des.C i.2)^2)) := by
  change raw des.lam ell (des.C i.2) g δ τ ρ u v i.1 (0,0) = _
  simp only [raw,A₁,A₂,mul_zero,zero_mul,add_zero,Pval,S_zero _ _ lam_pos,zero_div,zero_add]

omit des in
theorem shape_aux (s b τ π C : ℝ)
    (h : s^2 + τ*(1+C^2)^2*(b+2*π*s) = 0) :
    let P := s / (1+C^2) + τ*π*(1+C^2)
    s+τ*π*(1+C^2)^2 - (1+C^2)*P = 0 ∧ P^2+τ*b-τ^2*π^2*(1+C^2)^2=0 := by
  have hn : 0 < 1+C^2 := by positivity
  dsimp
  constructor
  · field_simp; ring
  · field_simp
    linear_combination h

theorem point_shape (g δ τ ρ u v : ℝ) (i : Oval.Label) (y : Oval.Plane)
    (hy : y ∈ (data g δ).curve τ i) :
    let C := des.C i.2
    let l := des.lam
    let π := πD g i.1
    ∃ a b P : ℝ, (data g δ).point τ ρ u v i y =
      lift C τ ρ δ u v (if i.1=1 then 1 else 0) (if i.1=2 then 1 else 0) a b P ∧
      B₁ l C (r₁ l i.1) a b + g*B₂ l C (r₂ l i.1) a b + τ*π*(1+C^2)^2 - (1+C^2)*P = 0 ∧
      P^2 + τ*B₁ l C (r₁ l i.1) a b - τ^2*π^2*(1+C^2)^2 = 0 := by
  let a := A₁ des.lam ell i.1 (des.C i.2) y.1 y.2
  let b := A₂ des.lam ell i.1 (des.C i.2) y.1 y.2
  exact ⟨a,b,Pval des.lam g τ i.1 (des.C i.2) a b,rfl,
    shape_aux (S des.lam g i.1 (des.C i.2) a b)
      (B₁ des.lam (des.C i.2) (r₁ des.lam i.1) a b) τ (πD g i.1) (des.C i.2) hy⟩

#print axioms point_zero
#print axioms point_shape
end Closing.ExplicitOval
