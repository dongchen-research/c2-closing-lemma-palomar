module

public import ContactShape

@[expose] public section
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic Closing.Analytic.Polar
namespace ContactShape
variable (q : Contact ℂ) (g f : Row ℂ) (b c : Base ℂ) (a₀ a₁ a₂ u v : ℂ)

theorem V_eq (hc : u^2+v^2=1) :
    V q 1 u v (Z q u v) = v*q.d := by
  simp only [V,Z,liftD,liftV]
  linear_combination -q.δ*(q.c+q.d)*hc

theorem Wa_eq (he : q.d^2 = a₀+a₁*q.c+a₂*q.d) (hc : u^2+v^2=1) :
    Wa q a₀ a₁ a₂ 1 u v (Z q u v) = v*q.d^2 := by
  unfold Wa
  rw [V_eq q u v hc]
  simp only [Z,liftD,liftV]
  linear_combination -v*he

theorem aux_eq (hx : q.x^2 = q.x) (hd : q.d = q.c^2)
    (he : q.d^2 = a₀+a₁*q.c+a₂*q.d) (hc : u^2+v^2=1) :
    aux q a₀ a₁ a₂ 1 u v (Z q u v) = 0 := by
  unfold aux
  rw [V_eq q u v hc,Wa_eq q _ _ _ u v he hc]
  simp only [Z,liftD,liftV,Closing.Analytic.Polar.Xi]
  linear_combination -q.δ*u^2*hx + q.δ*(q.c+q.d)^2*hc - v*hd

set_option maxHeartbeats 2000000 in
theorem all_rows (hδ : q.δ ≠ 0) (hx : q.x^2 = q.x) (hy : q.y^2 = q.y)
    (hxy : q.x*q.y=0) (hd : q.d = q.c^2)
    (he : q.d^2 = a₀+a₁*q.c+a₂*q.d) (hc : u^2+v^2=1)
    (hG : G₁ q g b = 0) (hF : G₂ q f c = 0) (i : Form) :
    entry (forms q g f b c a₀ a₁ a₂ 1 u v (Z q u v)) i = 0 := by
  cases i <;> dsimp only [entry,forms,output]
  case aux => exact aux_eq _ _ _ _ _ _ hx hd he hc
  case L1 => exact (L₁ q g b u v hx hxy).trans hG
  case L2 => exact (L₂ q f c u v hx hy hxy).trans hF
  case K1 => rw [K₁ q g b u v hδ hd,hG,mul_zero]
  case K2 => rw [K₂ q g f b c u v hδ hd,hG,hF,mul_zero,mul_zero,sub_zero]
  case clock => linear_combination -hc
  all_goals simp only [Z,liftV,liftD,Closing.Analytic.Polar.Xi,one_mul]
  case x => exact sub_eq_zero.mpr hx
  case y => exact sub_eq_zero.mpr hy
  case xy => exact hxy
  case X => linear_combination q.δ^2*u^2*hx - hd
  case Y => linear_combination q.δ^2*u^2*hx + he
  case dC => linear_combination -u^2*hd
  case dD => linear_combination u^2*he
  case last => linear_combination -(2*u+q.δ*u*v)*hd - q.δ*u*v*he
  all_goals ring

#print axioms all_rows
end ContactShape
end C2.Transfer
