module

public import ExplicitOval

@[expose] public section
/-! Expanded scalar equation and coercivity of the plane section. -/
noncomputable section
namespace Closing.ExplicitOval
open Filter Topology
set_option linter.concreteInstances false

def μ₁ (l L : ℝ) (d : Fin 3) :=
  L^2*(2*r₁ l d*v₁ l+l*(r₁ l d*v₂ l+r₂ l d*v₁ l))
def μ₂ (l L : ℝ) (d : Fin 3) :=
  L^2*(2*r₂ l d*v₂ l+l*(r₁ l d*v₂ l+r₂ l d*v₁ l))
def ν₁ (l L : ℝ) := L^2*((v₁ l)^2+l*v₁ l*v₂ l)
def ν₂ (l L : ℝ) := L^2*((v₂ l)^2+l*v₁ l*v₂ l)
def μ (l L g : ℝ) (d : Fin 3) := μ₁ l L d+g*μ₂ l L d
def ν (l L g : ℝ) := ν₁ l L+g*ν₂ l L
def η (l L g : ℝ) (d : Fin 3) := μ₁ l L d+2*πD g d*μ l L g d
def χ (l L g : ℝ) (d : Fin 3) := ν₁ l L+2*πD g d*ν l L g

theorem shifted (l L : ℝ) (hl : 0 < l) (d : Fin 3) (C t H : ℝ) :
    let a := A₁ l L d C t H
    let b := A₂ l L d C t H
    B₁ l C (r₁ l d) a b = L^2*r₁ l d*t^2 + H*(μ₁ l L d*t+ν₁ l L*H+δ₁ l L d*C) ∧
    B₂ l C (r₂ l d) a b = L^2*r₂ l d*t^2 + H*(μ₂ l L d*t+ν₂ l L*H+δ₂ l L d*C) := by
  dsimp only [A₁,A₂,B₁,B₂,μ₁,μ₂,ν₁,ν₂,δ₁,δ₂]
  constructor
  · linear_combination (C+L*t)^2*(fixed l hl d).1
  · linear_combination (C+L*t)^2*(fixed l hl d).2

theorem cancels (l g : ℝ) (hg : 0 < g) (d : Fin 3) :
    r₁ l d + 2*πD g d*(r₁ l d+g*r₂ l d) = 0 := by
  have h : 0 < 1+g := by positivity
  fin_cases d <;> norm_num [πD,r₁,r₂] <;> field_simp <;> ring

structure Coeff where
  a : ℝ
  d : ℝ
  s : ℝ
  m : ℝ
  n : ℝ
  e : ℝ
  f : ℝ

def coeff (l L g : ℝ) (d : Fin 3) : Coeff :=
  ⟨α l L g d,D l L g d,σ l L g d,μ l L g d,ν l L g,η l L g d,χ l L g d⟩

namespace Coeff
variable (k : Coeff)
def K (C t H : ℝ) := k.m*t+k.n*H+k.d*C
def R (C t H : ℝ) := k.s*C-k.e*t-k.f*H
def U (C t H : ℝ) := k.a*t^2 + H*k.K C t H
def J (C τ t H : ℝ) :=
  τ*(1+C^2)^2 * k.R C t H - k.K C t H * (2*k.a*t^2+H*k.K C t H)
def eqn (C τ t H : ℝ) := k.U C t H ^ 2 = τ*(1+C^2)^2 * H * k.R C t H

theorem eqn_iff (C τ t H : ℝ) : k.eqn C τ t H ↔ H*k.J C τ t H = k.a^2*t^4 := by
  unfold eqn U J
  constructor <;> intro he <;> linear_combination -he

theorem J_origin (C τ : ℝ) : k.J C τ 0 0 = τ*(1+C^2)^2*k.s*C := by
  unfold J R K
  ring

def admissible : Prop :=
  0 < k.a ∧ 0 < k.d ∧ 0 < k.s ∧
  1 < k.s*k.a ∧ (k.s*k.m+k.d*k.e)^2 < 4*(k.s*k.a-1)*(k.s*k.n+k.d*k.f-1)

theorem coercive (hk : k.admissible) (C t H : ℝ) :
    t^2+H^2 ≤ k.s*k.U C t H - k.d*H*k.R C t H := by
  obtain ⟨_,_,_,ha,hb⟩ := hk
  have hp : 0 < 4*(k.s*k.a-1) := by linarith
  apply (mul_le_mul_iff_right₀ hp).mp
  unfold U K R
  have hv := mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg H)
  linarith only [hv,sq_nonneg (2*(k.s*k.a-1)*t+(k.s*k.m+k.d*k.e)*H)]

theorem shrink (hk : k.admissible) (C τ t H : ℝ) (hτ : 0 < τ) (he : k.eqn C τ t H) :
    4*k.d*(t^2+H^2) ≤ τ*(1+C^2)^2*k.s^2 := by
  let T := τ*(1+C^2)^2
  have hT : 0 < T := by unfold T; positivity
  have hd := hk.2.1
  apply (mul_le_mul_iff_right₀ hT).mp
  have hv := mul_le_mul_of_nonneg_left (k.coercive hk C t H)
    (show 0 ≤ T*(4*k.d) by positivity)
  change T * (4*k.d*(t^2+H^2)) ≤ T*(T*k.s^2)
  change k.U C t H ^ 2 = T * H * k.R C t H at he
  linear_combination hv + sq_nonneg (2*k.d*k.U C t H - T*k.s) + 4*k.d^2*he

theorem sign (C τ t H : ℝ) (hτ : 0 < τ) (ha : 0 < k.a) (hr : 0 < C*k.R C t H)
    (he : k.eqn C τ t H) : (t,H) = ((0,0) : Oval.Plane) ∨ 0 < C*H := by
  by_cases hh : H = 0
  · left
    subst H
    have h := (k.eqn_iff _ _ _ _).mp he
    have ht : t = 0 := by
      by_contra ht
      have hp : 0 < k.a^2*t^4 := by positivity
      rw [zero_mul] at h
      exact hp.ne h
    rw [ht]
  right
  have hn : k.R C t H ≠ 0 := right_ne_zero_of_mul hr.ne'
  have hp : 0 < H*k.R C t H := by
    apply lt_of_le_of_ne _ (mul_ne_zero hh hn).symm
    apply nonneg_of_mul_nonneg_right _ (show 0 < τ*(1+C^2)^2 by positivity)
    rw [← mul_assoc, ← he]
    exact sq_nonneg _
  have h := mul_pos hr hp
  apply pos_of_mul_pos_left _ (sq_nonneg (k.R C t H))
  convert h using 1
  ring

theorem bound (C τ t H : ℝ) (ha : 0 < k.a) (hj : |k.J C τ t H| < 4*k.a^2)
    (he : k.eqn C τ t H) : |t|^4 ≤ 4 * |H| := by
  have h := congrArg abs ((k.eqn_iff _ _ _ _).mp he)
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg k.a),abs_pow] at h
  apply (mul_le_mul_iff_right₀ (pow_pos ha 2)).mp
  rw [← h]
  linarith only [mul_le_mul_of_nonneg_left hj.le (abs_nonneg H)]

end Coeff

theorem scalar_iff (l L g τ : ℝ) (hl : 0 < l) (hg : 0 < g) (d : Fin 3) (C t H : ℝ) :
    Φ l L g τ d C t H = 0 ↔ (coeff l L g d).eqn C τ t H := by
  let a := A₁ l L d C t H
  let b := A₂ l L d C t H
  let k := coeff l L g d
  obtain ⟨h₁,h₂⟩ := shifted l L hl d C t H
  have hu : S l g d C a b = k.U C t H := by
    unfold S
    rw [h₁,h₂]
    dsimp only [k,Coeff.U,Coeff.K,coeff,α,D,μ,ν]
    ring
  have hw : W l g d C a b = -H*k.R C t H := by
    unfold W
    rw [hu,h₁]
    dsimp only [k,Coeff.U,Coeff.R,Coeff.K,coeff,σ,η,χ,α]
    linear_combination L^2*t^2*(cancels l g hg d)
  change S l g d C a b ^ 2 + τ*(1+C^2)^2*W l g d C a b = 0 ↔ _
  rw [hu,hw]
  unfold Coeff.eqn
  constructor <;> intro h <;> linear_combination h

set_option maxHeartbeats 600000 in
theorem nominal (d : Fin 3) : (coeff (101/102) 1 (17/16) d).admissible := by
  fin_cases d <;> norm_num [Coeff.admissible,coeff,α,D,σ,μ,ν,η,χ,μ₁,μ₂,ν₁,ν₂,δ₁,δ₂,v₁,v₂,r₁,r₂,πD]

#print axioms scalar_iff
#print axioms nominal
#print axioms Coeff.shrink
#print axioms Coeff.sign
end Closing.ExplicitOval
