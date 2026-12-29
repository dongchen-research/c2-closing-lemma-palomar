module

public import MovingLift

@[expose] public section
/-! Recover the seven original coordinates from the first nine equations.
The residual s is the excess of the last slot T_P over uP. -/
noncomputable section
namespace C2.Transfer.Moving
open C2.Compatibility.Special Closing.Analytic.Polar

def F (p : Tuple) (u v : ℝ) (z : Closing.Angular.U) :=
  entry (inputQuadrics p (embed (1,![u,v],z)))

structure Initial (p : Tuple) (c u v : ℝ) (z : Closing.Angular.U) : Prop where
  first : ∀ i, i ∈ ([Form.x,.y,.Z,.TC,.TD,.TA,.TB,.X,.Y,.L1,.K1] : List Form) →
    F p u v z i = 0
  last : p .nu * (F p u v z .L2 + 150*F p u v z .xy + F p u v z .dC +
    F p u v z .dD + F p u v z .aux/p .del) + (c:ℂ)*F p u v z .K2 = 0

def unlift (p : Tuple) (u : ℂ) (z : Lift ℂ) : Contact ℂ :=
  ⟨p .del,p .nu,z.x,z.y,z.X+p .del*u*z.x,z.Y-p .del*u*z.x,z.a,z.b,z.R-p .nu*u*z.y⟩

def shifted (q : Contact ℂ) (u v s : ℂ) : Lift ℂ :=
  { ContactShape.Z q u v with T := u*q.P + s }

def R (p : Tuple) (u v : ℂ) (z : Lift ℂ) :=
  entry (forms (contact p .o .a) (gRow p) (fRow p) (gBase p) (fBase p)
    (a₀ p) (a₁ p) (a₂ p) 1 u v z)

structure First (p : Tuple) (u v : ℂ) (z : Lift ℂ) : Prop where
  eq : ∀ i, i ∈ ([Form.x,.y,.Z,.TC,.TD,.TA,.TB,.X,.Y] : List Form) → R p u v z i = 0

def inLift (z : Closing.Angular.U) := liftD (embed (1,0,z))

theorem initial_first {p : Tuple} {c u v : ℝ} {z : Closing.Angular.U}
    (h : Initial p c u v z) : First p u v (inLift z) := by
  constructor
  intro i hi
  have he : F p u v z i = 0 := h.first _ (by
    cases i <;> first | decide | exact False.elim (by revert hi; decide))
  exact he

variable (p : Tuple) (u v : ℂ) (z : Lift ℂ)

theorem recover (h : First p u v z) :
    let q := unlift p u z
    q.x^2 = q.x ∧ q.y^2 = q.y ∧ q.d = q.c^2 ∧
    q.d^2 = a₀ p + a₁ p*q.c + a₂ p*q.d ∧ z = shifted q u v (z.T-u*q.P) := by
  have hx := h.eq .x (by decide)
  have hy := h.eq .y (by decide)
  have hZ := h.eq .Z (by decide)
  have hC := h.eq .TC (by decide)
  have hD := h.eq .TD (by decide)
  have ha := h.eq .TA (by decide)
  have hb := h.eq .TB (by decide)
  have hX := h.eq .X (by decide)
  have hY := h.eq .Y (by decide)
  simp only [R,entry,forms,output,contact,one_mul,one_pow,mul_one]
    at hx hy hZ hC hD ha hb hX hY
  have he : Closing.Analytic.Polar.Xi u v z = u^2*z.x := by
    unfold Closing.Analytic.Polar.Xi at hC hD ⊢
    linear_combination u*hZ - v*(hC+hD)
  rw [he] at hC hD hX hY
  dsimp only [unlift]
  refine ⟨sub_eq_zero.mp hx,sub_eq_zero.mp hy,?_,?_,?_⟩
  · linear_combination -hX + (p .del)^2*u^2*hx + 2*p .del*z.x*hC
  · linear_combination hY - (p .del)^2*u^2*hx + 2*p .del*z.x*hD
  · cases z
    simp only [shifted,ContactShape.Z,liftD,liftV,Lift.mk.injEq,one_mul]
    simp only at hC hD hZ ha hb
    repeat' apply And.intro
    all_goals first | trivial | ring1 | linear_combination hC | linear_combination hD | linear_combination hZ | linear_combination ha | linear_combination hb

theorem type_of_binary (x y : ℂ) (hx : x^2=x) (hy : y^2=y) (hne : x ≠ 1 ∨ y ≠ 1) :
    ∃ l : Label, x = (Lab l).1 ∧ y = (Lab l).2.1 := by
  have ht (a : ℂ) (h : a^2=a) : a=0 ∨ a=1 := by
    have hz : a*(a-1) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hz).imp_right sub_eq_zero.mp
  rcases ht x hx with rfl|rfl <;> rcases ht y hy with rfl|rfl
  · exact ⟨.o,rfl,rfl⟩
  · exact ⟨.y,rfl,rfl⟩
  · exact ⟨.x,rfl,rfl⟩
  · simp at hne

theorem digit_of_root (a : ℂ) (ha : (a^2)^2 = a₀ p + a₁ p*a + a₂ p*a^2) :
    ∃ e, a = digit p e := by
  have h : (a-digit p .a)*(a-digit p .b)*(a-digit p .c)*(a-digit p .d)=0 := by
    rw [←quartic_identity]
    linear_combination ha
  simp only [mul_eq_zero,sub_eq_zero] at h
  rcases h with ((h|h)|h)|h
  · exact ⟨.a,h⟩
  · exact ⟨.b,h⟩
  · exact ⟨.c,h⟩
  · exact ⟨.d,h⟩

theorem contact_of_first (h : First p u v z) (hne : z.x ≠ 1 ∨ z.y ≠ 1) :
    ∃ l e s, z = shifted (point p l e z.a z.b (z.R-p .nu*u*z.y)) u v s := by
  obtain ⟨hx,hy,hd,he,hz⟩ := recover p u v z h
  obtain ⟨l,hl,hy'⟩ := type_of_binary _ _ hx hy hne
  rw [hd] at he
  obtain ⟨e,hc⟩ := digit_of_root p _ he
  have hq : unlift p u z = point p l e z.a z.b (z.R-p .nu*u*z.y) := by
    simp only [unlift,point,contact,Contact.mk.injEq]
    exact ⟨⟨⟩,⟨⟩,hl,hy',hc,hd.trans (congrArg (·^2) hc),⟨⟩,⟨⟩,⟨⟩⟩
  refine ⟨l,e,z.T-u*(unlift p u z).P,?_⟩
  rw [←hq]
  exact hz
#print axioms contact_of_first
end C2.Transfer.Moving
