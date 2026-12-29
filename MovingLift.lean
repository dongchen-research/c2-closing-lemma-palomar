module

public import RealBuild

@[expose] public section
/-! The lifted quadrics for arbitrary points of the moving ovals.
Only the two original scalar equations on A₁,A₂,P are required. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special
open Closing.Analytic.Polar
open ContactShape (Z all_rows)

namespace Moving
variable (p : Tuple) (l : Label) (e : Digit) (a b P : ℂ)

def point : Contact ℂ := { contact p l e with a := a, b := b, P := P }

def B₁ := a^2 + p .lam*a*b - 2*digit p e*a + dirA p l*digit p e^2
def B₂ := b^2 + p .lam*a*b - 2*digit p e*b + dirB p l*digit p e^2

def G₁ := B₁ p l e a b + p .g*B₂ p l e a b +
  p .tau*piD p l*(1+digit p e^2)^2 - (1+digit p e^2)*P
def G₂ := P^2 + p .tau*B₁ p l e a b - (p .tau)^2*piD p l^2*(1+digit p e^2)^2

theorem shape_identity :
    ContactShape.G₁ (point p l e a b P) (gRow p) (gBase p) = G₁ p l e a b P ∧
    ContactShape.G₂ (point p l e a b P) (fRow p) (fBase p) = G₂ p l e a b P := by
  cases l <;> constructor
  all_goals
    simp only [ContactShape.G₁,ContactShape.G₂,ContactShape.B,point,contact,Row.F,Row.A,
      G₁,G₂,B₁,B₂,Lab,dirA,dirB,gRow,fRow,gBase,fBase,yrow,baseRow,coeff_zero p e]
    ring

def Phi := (B₁ p l e a b + p .g*B₂ p l e a b)^2 +
  p .tau*(1+digit p e^2)^2*(B₁ p l e a b + 2*piD p l*(B₁ p l e a b + p .g*B₂ p l e a b))

theorem reduced_identity (h : G₁ p l e a b P = 0) :
    Phi p l e a b = (1+digit p e^2)^2*G₂ p l e a b P := by
  unfold Phi G₂
  unfold G₁ at h
  linear_combination (B₁ p l e a b + p .g*B₂ p l e a b +
    p .tau*piD p l*(1+digit p e^2)^2 + (1+digit p e^2)*P)*h

theorem reduced_iff (hp : AlgebraicIndependent ℚ p) (h : G₁ p l e a b P = 0) :
    Phi p l e a b = 0 ↔ G₂ p l e a b P = 0 := by
  rw [reduced_identity _ _ _ _ _ _ h,mul_eq_zero]
  simp [tuple_digit_B p hp e]

theorem all_inputs (hδ : p .del ≠ 0) (hG : G₁ p l e a b P = 0) (hF : G₂ p l e a b P = 0)
    (u v : ℂ) (hu : u^2+v^2=1) (i : Form) :
    entry (inputQuadrics p (liftV (point p l e a b P) 1 u v)) i = 0 := by
  have h := shape_identity p l e a b P
  have hz := all_rows (point p l e a b P) (gRow p) (fRow p) (gBase p) (fBase p)
      (a₀ p) (a₁ p) (a₂ p) u v hδ
      (by cases l <;> simp [point,contact,Lab])
      (by cases l <;> simp [point,contact,Lab])
      (by cases l <;> simp [point,contact,Lab]) rfl (quartic_value p e) hu (h.1.trans hG) (h.2.trans hF) i
  have he : forms (contact p .o .a) (gRow p) (fRow p) (gBase p) (fBase p)
      (a₀ p) (a₁ p) (a₂ p) 1 u v (Z (point p l e a b P) u v) =
    forms (point p l e a b P) (gRow p) (fRow p) (gBase p) (fBase p)
      (a₀ p) (a₁ p) (a₂ p) 1 u v (Z (point p l e a b P) u v) :=
    global_rows _ _ _ _ _ rfl rfl _ _ _ _ _ _ _
  rw [←he] at hz
  exact hz

theorem all_projections (hδ : p .del ≠ 0) (hG : G₁ p l e a b P = 0) (hF : G₂ p l e a b P = 0)
    (u v : ℂ) (hu : u^2+v^2=1) :
    quadG p (liftV (point p l e a b P) 1 u v) = 0 := by
  funext r
  simp only [quadG,project,all_inputs p l e a b P hδ hG hF u v hu,
    mul_zero,Finset.sum_const_zero,Pi.zero_apply]

#print axioms reduced_iff
#print axioms all_projections
end Moving
end C2.Transfer
