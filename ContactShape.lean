module

public import CircleTests

@[expose] public section
/-! The actual contact zeros of all 22 quadrics. First, the four shape
equations with arbitrary coefficients. We only use the binary and digit
identities and the two equations of the unlifted contact. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic Closing.Analytic.Polar
namespace ContactShape
variable (q : Contact ℂ) (g f : Row ℂ) (b c : Base ℂ) (u v : ℂ)

def Z := liftD (liftV q 1 u v)

def B :=
  g.F q.a q.b - 2*q.c*g.A q.a q.b + q.y*(g.α+g.β*q.c+g.γ*q.d) +
    b.α+b.β*q.c+b.γ*q.d+q.x*(b.ax+b.bx*q.c+b.cx*q.d)

def G₁ := B q g b - (1+q.d)*q.P
def G₂ := B q f c + q.P^2

theorem I (hδ : q.δ ≠ 0) (hd : q.d = q.c^2) :
    (1*(Z q u v).D - (Z q u v).X*(Z q u v).C)/q.δ = u^2*q.x*q.c := by
  rw [div_eq_iff hδ]
  simp only [Z,liftV,liftD,hd]
  ring

theorem J (hδ : q.δ ≠ 0) :
    ((Z q u v).Y*(Z q u v).C - (Z q u v).X*(Z q u v).D)/q.δ = u^2*q.x*(q.c+q.d) := by
  rw [div_eq_iff hδ]
  simp only [Z,liftV,liftD]
  ring

theorem baseK_eq (hδ : q.δ ≠ 0) (hd : q.d = q.c^2) :
    baseK q b 1 u v (Z q u v) =
    u^2 * (b.α+b.β*q.c+b.γ*q.d+q.x*(b.ax+b.bx*q.c+b.cx*q.d)) := by
  unfold baseK
  rw [I q u v hδ hd,J q u v hδ]
  simp only [Z,liftV,liftD,Closing.Analytic.Polar.Xi]
  ring

theorem L₁ (hx : q.x^2 = q.x) (hxy : q.x*q.y = 0) :
    fullL₁ q g b 1 u (Z q u v) = G₁ q g b := by
  simp only [fullL₁,formL,baseL,Z,liftD,liftV,G₁,B,Row.F,Row.A]
  linear_combination q.δ*u*(b.cx-b.bx)*hx + q.δ*u*(g.γ-g.β-q.ν*u)*hxy

theorem L₂ (hx : q.x^2 = q.x) (hy : q.y^2 = q.y) (hxy : q.x*q.y = 0) :
    fullL₂ q f c 1 u (Z q u v) = G₂ q f c := by
  simp only [fullL₂,formL,baseL,Z,liftD,liftV,G₂,B,Row.F,Row.A]
  linear_combination q.δ*u*(c.cx-c.bx)*hx + q.ν^2*u^2*hy + q.δ*u*(f.γ-f.β)*hxy

theorem K₁ (hδ : q.δ ≠ 0) (hd : q.d = q.c^2) :
    fullK₁ q g b 1 u v (Z q u v) = (q.ν*u^2-g.m*u)*G₁ q g b := by
  unfold fullK₁
  rw [baseK_eq q b u v hδ hd]
  simp only [formK,formW,baseW,Z,liftD,liftV,G₁,B,Row.F,Row.A,Row.m]
  ring

theorem K₂ (hδ : q.δ ≠ 0) (hd : q.d = q.c^2) :
    fullK₂ q g f b c 1 u v (Z q u v) = q.ν*u^2*G₂ q f c - f.m*u*G₁ q g b := by
  unfold fullK₂
  rw [baseK_eq q c u v hδ hd]
  simp only [formK,formW,baseW,Z,liftD,liftV,G₁,G₂,B,Row.F,Row.A,Row.m]
  ring

#print axioms K₂
end ContactShape
end C2.Transfer
