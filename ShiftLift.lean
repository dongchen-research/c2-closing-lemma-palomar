module

public import RecoverLift

@[expose] public section
/-! Eliminate the last free lift slot using the recovered shape rows. -/
noncomputable section
namespace C2.Transfer.Moving
open C2.Compatibility.Special Closing.Analytic.Polar

theorem shift_L (q : Contact ℂ) (g : Row ℂ) (b : Base ℂ) (u v s : ℂ) :
    fullL₁ q g b 1 u (shifted q u v s) =
      fullL₁ q g b 1 u (ContactShape.Z q u v) + q.δ*q.x*s := by
  simp only [fullL₁,formL,baseL,shifted,ContactShape.Z,liftD,liftV]
  ring

theorem shift_K (q : Contact ℂ) (g : Row ℂ) (b : Base ℂ) (u v s : ℂ) :
    fullK₁ q g b 1 u v (shifted q u v s) =
      fullK₁ q g b 1 u v (ContactShape.Z q u v) + (g.n q-q.ν*u*(1+q.d))*s := by
  simp only [fullK₁,formK,formW,baseK,baseW,shifted,ContactShape.Z,liftD,liftV,Row.m,Row.n,
    Closing.Analytic.Polar.Xi]
  ring

def slope (p : Tuple) (l : Label) (e : Digit) (u : ℂ) :=
  let q := contact p l e
  (gRow p).n q + q.δ*q.x*u*(gRow p).m - q.ν*u*(1+q.d+q.δ*u*q.x)

def Slopes (p : Tuple) : Prop := ∀ l e (u : ℝ), |u| ≤ 1 → slope p l e u ≠ 0

variable (p : Tuple) (l : Label) (e : Digit) (a b P u v : ℂ)

theorem solve_s (s : ℂ) (hδ : p .del ≠ 0) (hn : slope p l e u ≠ 0)
    (hL : R p u v (shifted (point p l e a b P) u v s) .L1 = 0)
    (hK : R p u v (shifted (point p l e a b P) u v s) .K1 = 0) :
    s = 0 ∧ G₁ p l e a b P = 0 := by
  let q := point p l e a b P
  have hx : q.x^2 = q.x := by cases l <;> simp [q,point,contact,Lab]
  have hxy : q.x*q.y = 0 := by cases l <;> simp [q,point,contact,Lab]
  change fullL₁ q (gRow p) (gBase p) 1 u (shifted q u v s) = 0 at hL
  change fullK₁ q (gRow p) (gBase p) 1 u v (shifted q u v s) = 0 at hK
  rw [shift_L,ContactShape.L₁ q _ _ u v hx hxy] at hL
  rw [shift_K,ContactShape.K₁ q _ _ u v hδ rfl] at hK
  have hs : s = 0 := by
    apply (mul_eq_zero.mp (show slope p l e u * s = 0 from ?_)).resolve_left hn
    change ((gRow p).n q + q.δ*q.x*u*(gRow p).m - q.ν*u*(1+q.d+q.δ*u*q.x))*s = 0
    linear_combination hK - (q.ν*u^2-(gRow p).m*u)*hL
  rw [hs,mul_zero,add_zero] at hL
  exact ⟨hs,(shape_identity p l e a b P).1.symm.trans hL⟩

def lastCombination (p : Tuple) (c : ℂ) (w : Form → ℂ) :=
  p .nu * (w .L2 + 150*w .xy + w .dC + w .dD + w .aux/p .del) + c*w .K2

theorem last_value (c : ℂ) (hδ : p .del ≠ 0) (hu : u^2+v^2=1) (hG : G₁ p l e a b P = 0) :
    lastCombination p c (R p u v (ContactShape.Z (point p l e a b P) u v)) =
    p .nu * (1+c*u^2)*G₂ p l e a b P := by
  let q := point p l e a b P
  let z := ContactShape.Z q u v
  have hx : q.x^2 = q.x := by cases l <;> simp [q,point,contact,Lab]
  have hy : q.y^2 = q.y := by cases l <;> simp [q,point,contact,Lab]
  have hxy : q.x*q.y = 0 := by cases l <;> simp [q,point,contact,Lab]
  have hd : q.d^2 = a₀ p + a₁ p*q.c + a₂ p*q.d := quartic_value p e
  have hC : R p u v z .dC = 0 := by
    change (u*q.c)^2-u*(u*q.c^2)=0; ring
  have hD : R p u v z .dD = 0 := by
    change (u*q.d)^2-(a₀ p*u^2+a₁ p*u*(u*q.c)+a₂ p*u*(u*q.d)) = 0
    linear_combination u^2*hd
  have hA : R p u v z .aux = 0 := ContactShape.aux_eq q _ _ _ u v hx rfl hd hu
  have hxy' : R p u v z .xy = 0 := by
    change (1*q.x)*(1*q.y)=0; rw [one_mul,one_mul,hxy]
  have hL : R p u v z .L2 = G₂ p l e a b P :=
    (ContactShape.L₂ q (fRow p) (fBase p) u v hx hy hxy).trans (shape_identity _ _ _ _ _ _).2
  have hK : R p u v z .K2 = p .nu*u^2*G₂ p l e a b P := by
    have h := ContactShape.K₂ q (gRow p) (fRow p) (gBase p) (fBase p) u v hδ rfl
    rw [(shape_identity p l e a b P).2,(shape_identity p l e a b P).1,hG,mul_zero,sub_zero] at h
    exact h
  unfold lastCombination
  rw [hC,hD,hA,hxy',hL,hK,zero_div]
  ring

#print axioms solve_s
#print axioms last_value
end C2.Transfer.Moving
