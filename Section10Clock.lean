module

public import Section10Rank
public import Mathlib.LinearAlgebra.Prod

@[expose] public section
/-! Clock variations in §§10.3–10.4 for the 22 forms of Section10Rank.
Symmetric differencing gives twice the partial derivative. All components
retain the two factors δ and ν which clear denominators in Section10Rank. -/
namespace Closing.Analytic.Polar
variable {L : Type*} [Field L]
variable (p : Contact L) (g f : Row L) (b c : Base L)

/-- The four scalar expressions in §10.4. -/
abbrev Four (L : Type*) := L × L × L × L

def four (δ a₁ a₂ M : L) (d : Lift L) : Four L :=
  let X := d.X+δ*d.Z
  let Y := d.Y-δ*d.Z
  (X+Y,d.C+d.D,M*(X-Y)-(1+a₁-a₂)*Y,M*(d.C-d.D)+a₁*d.C-(1-a₂)*d.D)

/-- Inclusion into the full 22-row list, independent of the contact. -/
def emit (δ ν : L) (b c : Base L) (q : Four L) : Result L :=
  let A := q.1
  let B := q.2.1
  let D := q.2.2.1
  let E := q.2.2.2
  ((0,0,-2*A,2*δ*B,-2*δ*B,0,0,2*δ^2*B,2*δ^2*B,0,0,2*(D-δ*B)),
   (0,0,-2*ν*b.ax*B,-2*ν*c.ax*B),
   (0,0,0,0,0,2*δ*E))

def emitLinear (δ ν : L) (b c : Base L) : Four L →ₗ[L] Result L where
  toFun := emit δ ν b c
  map_add' := by
    rintro ⟨a,d,e,f₁⟩ ⟨w,x,y,z⟩
    simp only [Prod.mk_add_mk,emit,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals ring
  map_smul' := by
    rintro t ⟨a,d,e,f₁⟩
    simp only [Prod.smul_mk,smul_eq_mul,emit,Prod.mk.injEq,RingHom.id_apply]
    repeat' apply And.intro
    all_goals ring

theorem emit_injective {δ ν : L} (htwo : (2:L) ≠ 0) (hδ : δ ≠ 0) :
    Function.Injective (emitLinear δ ν b c) := by
  rintro ⟨A,B,D,E⟩ ⟨F,G,H,I⟩ h
  change emit δ ν b c (A,B,D,E) = emit δ ν b c (F,G,H,I) at h
  simp only [emit,Prod.mk.injEq] at h
  obtain ⟨⟨_,_,hA,hB,_,_,_,_,_,_,_,hD⟩,_,⟨_,_,_,_,_,hE⟩⟩ := h
  have ea := mul_left_cancel₀ (neg_ne_zero.mpr htwo) hA
  have eb := mul_left_cancel₀ (mul_ne_zero htwo hδ) hB
  have ee := mul_left_cancel₀ (mul_ne_zero htwo hδ) hE
  subst F G I
  have ed := sub_left_inj.mp (mul_left_cancel₀ htwo hD)
  rw [ed]

set_option maxHeartbeats 2000000 in
theorem v_identity (a₀ a₁ a₂ : L) (d : Lift L) :
    derivative p g f b c a₀ a₁ a₂ 0 0 1 d =
      emitLinear p.δ p.ν b c (four p.δ a₁ a₂ (p.c+p.d) d) := by
  change _ = emit p.δ p.ν b c (four p.δ a₁ a₂ (p.c+p.d) d)
  dsimp only [derivative,output,diff,line,emit,four,aux,Wa,V,Xi,fullL₁,fullL₂,
    fullK₁,fullK₂,formL,formK,formW,baseL,baseK,baseW,Row.A,Row.F]
  simp only [Prod.mk.injEq,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,
    sub_zero,neg_mul,div_eq_mul_inv]
  repeat' apply And.intro
  all_goals first | trivial | ring

/-- The global quadrics do not depend on x,y,C,D,A₁,A₂,P.
Only the fixed lift parameters δ,ν from p occur in their coefficients. -/
theorem global_rows {q : Contact L} (hδ : p.δ = q.δ) (hν : p.ν = q.ν)
    (a₀ a₁ a₂ h u v : L) (D : (Lift L → L) → L) :
    output p g f b c a₀ a₁ a₂ h u v D = output q g f b c a₀ a₁ a₂ h u v D := by
  cases p
  cases q
  dsimp only at hδ hν
  subst_vars
  rfl

#print axioms emit_injective
#print axioms v_identity
#print axioms global_rows

/-- Coordinate formula for x+t y in the thirteen-dimensional input. -/
def mix (x y : Lift L) (t : L) : Lift L :=
  ⟨x.x+t*y.x,x.y+t*y.y,x.X+t*y.X,x.Y+t*y.Y,x.a+t*y.a,x.b+t*y.b,
   x.R+t*y.R,x.Z+t*y.Z,x.C+t*y.C,x.D+t*y.D,x.l+t*y.l,x.n+t*y.n,x.T+t*y.T⟩

def forms (a₀ a₁ a₂ h u v : L) (x : Lift L) : Result L :=
  output p g f b c a₀ a₁ a₂ h u v (fun Q => Q x)

set_option maxHeartbeats 5000000 in
/-- Polarization law for the same global list of quadrics on all sixteen
variables, with the same coefficients at every type and clock. -/
theorem global_quadrics (a₀ a₁ a₂ h u v i j k t : L) (x y : Lift L) :
    let Q := forms p g f b c a₀ a₁ a₂
    Q (h+t*i) (u+t*j) (v+t*k) (mix x y t) =
      Q h u v x + t • (Q (h+i) (u+j) (v+k) (mix x y 1)-Q h u v x-Q i j k y) +
      (t^2) • Q i j k y := by
  dsimp only [forms,mix,output,aux,Wa,V,Xi,fullL₁,fullL₂,fullK₁,fullK₂,
    formL,formK,formW,baseL,baseK,baseW,Row.A,Row.F]
  simp only [Prod.mk_sub_mk,Prod.mk_add_mk,Prod.smul_mk,Prod.mk.injEq,
    smul_eq_mul,one_mul,div_eq_mul_inv]
  repeat' apply And.intro
  all_goals ring

set_option maxHeartbeats 5000000 in
/-- The h,u,v coefficients of the derivative recover the derivative at
every clock without requiring the conic relation. -/
theorem clock_linear (a₀ a₁ a₂ h u v : L) (d : Lift L) :
    let D := derivative p g f b c a₀ a₁ a₂
    D h u v d = h • D 1 0 0 d + u • D 0 1 0 d + v • D 0 0 1 d := by
  dsimp only [derivative,output,diff,line,aux,Wa,V,Xi,fullL₁,fullL₂,fullK₁,fullK₂,
    formL,formK,formW,baseL,baseK,baseW,Row.A,Row.F]
  simp only [Prod.mk_add_mk,Prod.smul_mk,Prod.mk.injEq,smul_eq_mul,
    zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,sub_zero,div_eq_mul_inv]
  repeat' apply And.intro
  all_goals ring

#print axioms global_quadrics
#print axioms clock_linear
end Closing.Analytic.Polar
