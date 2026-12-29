module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
/-! # The unprojected contact equations in §10.2

The last four results give the distinct images, the two kernel descriptions
and the tangent identity for the 22 polarized rows of Section 10.2.
The hypotheses in Generic and Shape are instantiated in
generic_of_parameters and shape_zero, shape_one, shape_two respectively.
The calculation is over a field extension. It assumes transcendence of τ
over the other input coefficients and the indicated nonzero factors.
It does not prove the existence of the parameters or any projection theorem. -/

/-! Section 10.2. Finite points of the conic.
After eliminating the nine recovery equations, the remaining four
differentials have variables dE, dH, dP, ds.  We verify that the only
free variable is dE. The parameter τ may be transcendental in any
field extension, so the direction u need not be real. -/

namespace Closing.Analytic
open Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- An elementary resultant identity for polynomials of degree at most two. -/
theorem quadratic_elimination {a b c d e f u : L}
    (h : a + b*u + c*u^2 = 0) (g : d + e*u + f*u^2 = 0) :
    (a*f-c*d)^2 - (a*e-b*d)*(b*f-c*e) = 0 := by
  have r : a*f-c*d = -(b*f-c*e)*u := by
    linear_combination f*h - c*g
  have t : a*e-b*d = (b*f-c*e)*u^2 := by
    linear_combination e*h - b*g
  rw [r,t]
  ring

/-- At τ = 0 the second polynomial is a nonzero scalar times u²
and the first has nonzero value at u = 0.  This suffices even if the
first quadratic coefficient vanishes identically. -/
theorem disjoint_quadratics {τ : L} (hτ : Transcendental K τ)
    (a b c d e f : K[X]) (ha : a.eval 0 ≠ 0) (hf : f.eval 0 ≠ 0)
    (hd : d.eval 0 = 0) (he : e.eval 0 = 0) (u : L) :
    ¬ (aeval τ a + aeval τ b*u + aeval τ c*u^2 = 0 ∧
       aeval τ d + aeval τ e*u + aeval τ f*u^2 = 0) := by
  rintro ⟨h,g⟩
  have hz : (a*f-c*d)^2 - (a*e-b*d)*(b*f-c*e) = 0 := by
    apply transcendental_iff.mp hτ
    simp only [map_sub, map_mul, map_pow]
    exact quadratic_elimination h g
  have ht := congrArg (eval 0) hz
  simp [hd,he,ha,hf] at ht

/-- Here dx denotes the product δ x, sign is 1 - 2 y and B is 1 + D.
d1 and d2 denote the two variations of the plane equations G₁,G₂.
The last two rows below are the variations of ν K₁, ν K₂. -/
def fourRows (dx sign B ν m₁ m₂ n₁ n₂ P u d1 d2 ds : L) : Prop :=
  d1 + dx*ds = 0 ∧
  d2 + ν*sign*ds = 0 ∧
  ν*u^2*d1 - m₁*u*d1 + (n₁ - ν*u*B)*ds = 0 ∧
  ν*u^2*d2 - m₂*u*d1 + (n₂ + 2*ν*u*P)*ds = 0

theorem eliminate_ds {dx sign B ν m₁ m₂ n₁ n₂ P u d1 d2 ds : L}
    (h : fourRows dx sign B ν m₁ m₂ n₁ n₂ P u d1 d2 ds) (hs : ds ≠ 0) :
    n₁ + (dx*m₁-ν*B)*u + (-ν*dx)*u^2 = 0 ∧
    n₂ + (dx*m₂+2*ν*P)*u + (-(ν^2)*sign)*u^2 = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  constructor
  · refine (mul_eq_zero.mp ?_).resolve_right hs
    linear_combination h₃ - (ν*u^2-m₁*u)*h₁
  · refine (mul_eq_zero.mp ?_).resolve_right hs
    linear_combination h₄ - ν*u^2*h₂ + m₂*u*h₁

/-- The two shape equations have independent derivatives with respect to H,P.
Here gH and fH are the H derivatives of g·B_d and f₀·B_d. -/
theorem shape_derivatives {gH fH B τ P dH dP : L}
    (det : 2*P*gH + B*τ*fH ≠ 0)
    (h₁ : gH*dH - B*dP = 0) (h₂ : τ*fH*dH + 2*P*dP = 0) :
    dH = 0 ∧ dP = 0 := by
  constructor
  · refine (mul_eq_zero.mp ?_).resolve_left det
    linear_combination 2*P*h₁ + B*h₂
  · refine (mul_eq_zero.mp ?_).resolve_left det
    linear_combination gH*h₂ - τ*fH*h₁

theorem finite_contact {τ : L} (hτ : Transcendental K τ)
    (dx sign B ν : K) (m₁ m₂ n₁ n₂ P : K[X])
    (hν : ν ≠ 0) (hsign : sign ≠ 0)
    (hn : n₁.eval 0 ≠ 0) (hm₂ : m₂.eval 0 = 0) (hn₂ : n₂.eval 0 = 0)
    (hP : P.eval 0 = 0)
    (u gH fH dH dP ds : L)
    (det : 2*aeval τ P*gH + algebraMap K L B*τ*fH ≠ 0) :
    fourRows (algebraMap K L dx) (algebraMap K L sign)
      (algebraMap K L B) (algebraMap K L ν)
      (aeval τ m₁) (aeval τ m₂) (aeval τ n₁) (aeval τ n₂) (aeval τ P)
      u (gH*dH - algebraMap K L B*dP) (τ*fH*dH + 2*aeval τ P*dP) ds
      ↔ dH = 0 ∧ dP = 0 ∧ ds = 0 := by
  constructor
  · intro h
    have hs : ds = 0 := by
      by_contra hnz
      apply disjoint_quadratics hτ n₁ (C dx*m₁-C ν*C B) (-C ν*C dx)
        n₂ (C dx*m₂+2*C ν*P) (-(C ν ^ 2)*C sign) hn
        (by simp [hν,hsign]) hn₂ (by simp [hm₂,hP]) u
      simp only [map_add, map_sub, map_neg, map_mul, map_pow, aeval_C, map_ofNat]
      exact eliminate_ds h hnz
    obtain ⟨h₁,h₂,_,_⟩ := h
    simp only [hs,mul_zero,add_zero] at h₁ h₂
    obtain ⟨a,b⟩ := shape_derivatives det h₁ h₂
    exact ⟨a,b,hs⟩
  · rintro ⟨rfl,rfl,rfl⟩
    simp [fourRows]

#print axioms finite_contact

/-- The y coefficient of Gᵢ is α + β C + γ D.
It is obtained from b D + t (1 + 2D + a₀ + a₁ C + a₂ D). -/
noncomputable def yM (a₁ a₂ : K) (b t : K[X]) : K[X] :=
  b + t * C (2+a₂) - t * C a₁

noncomputable def yN (a₀ a₁ a₂ M : K) (b t : K[X]) : K[X] :=
  yM a₁ a₂ b t - t * C (1+a₀) - t * C a₁ * C M

/-- At the contact, B = 1+D, M = C+D, π = π_d, Gdiff = g₂-g₁.
The determinant condition comes from (f₀+2π_d g)·b_d ≠ 0
and C_e ≠ 0. The K parameters can include δ and ν by algebraic
independence of the whole tuple in the manuscript. -/
theorem finite_contact_specialized {τ : L} (hτ : Transcendental K τ)
    (dx sign B ν M Gdiff a₀ a₁ a₂ π π₀ π₂ : K)
    (hν : ν ≠ 0) (hsign : sign ≠ 0) (hB : B ≠ 0) (hg : Gdiff ≠ 0)
    (u gH fH dH dP ds : L) (hslope : 2 * algebraMap K L π * gH + fH ≠ 0) :
    let t₁ := X * C (π₂ - π₀)
    let t₂ := X^2 * C (π₀^2 - π₂^2)
    fourRows (algebraMap K L dx) (algebraMap K L sign)
      (algebraMap K L B) (algebraMap K L ν)
      (aeval τ (yM a₁ a₂ (C Gdiff) t₁)) (aeval τ (yM a₁ a₂ (-X) t₂))
      (aeval τ (yN a₀ a₁ a₂ M (C Gdiff) t₁)) (aeval τ (yN a₀ a₁ a₂ M (-X) t₂))
      (τ * algebraMap K L π * algebraMap K L B) u
      (gH*dH - algebraMap K L B*dP)
      (τ*fH*dH + 2 * (τ * algebraMap K L π * algebraMap K L B) * dP) ds
      ↔ dH = 0 ∧ dP = 0 ∧ ds = 0 := by
  intro t₁ t₂
  have ht : τ ≠ 0 := by
    intro h
    exact X_ne_zero (transcendental_iff.mp hτ X (by simp [h]))
  have hBL : algebraMap K L B ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hB
  have hd : 2 * aeval τ (X * C π * C B) * gH + algebraMap K L B * τ * fH ≠ 0 := by
    rw [show 2 * aeval τ (X * C π * C B) * gH + algebraMap K L B * τ * fH =
          τ * algebraMap K L B * (2 * algebraMap K L π * gH + fH) by
        simp only [map_mul,aeval_X,aeval_C]
        ring]
    exact mul_ne_zero (mul_ne_zero ht hBL) hslope
  have h := finite_contact hτ dx sign B ν
    (yM a₁ a₂ (C Gdiff) t₁) (yM a₁ a₂ (-X) t₂)
    (yN a₀ a₁ a₂ M (C Gdiff) t₁) (yN a₀ a₁ a₂ M (-X) t₂)
    (X * C π * C B) hν hsign
    (by simp [yN,yM,t₁,hg]) (by simp [yM,t₂]) (by simp [yN,yM,t₂]) (by simp)
    u gH fH dH dP ds hd
  simpa only [map_mul, aeval_X, aeval_C] using h

#print axioms finite_contact_specialized

/-- The two digit rows have no common tangent at a simple root of
C⁴-a₂ C²-a₁ C-a₀, where D = C². -/
theorem simple_digit {c d a₁ a₂ dc dd : L}
    (hd : d = c^2) (hsimple : 4*c^3-2*a₂*c-a₁ ≠ 0)
    (h₁ : 2*c*dc = dd) (h₂ : 2*d*dd = a₁*dc+a₂*dd) :
    dc = 0 ∧ dd = 0 := by
  rw [hd] at h₂
  have hz : dc = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hsimple
    linear_combination h₂ + (2*c^2-a₂)*h₁
  exact ⟨hz,by rw [←h₁,hz,mul_zero]⟩

/-- Linearization of the nine recovery equations at h = 1.
The remaining lifted variables dot R and dot T_P may be recoded as
dot P and dot s once the two binary labels have zero variation. -/
theorem recover_finite
    {u v δ x y c d a₁ a₂ dx dy dX dY dZ dl dn dA₁ dA₂ db₁ db₂ : L}
    (hx : 2*x-1 ≠ 0) (hy : 2*y-1 ≠ 0)
    (hd : d = c^2) (hsimple : 4*c^3-2*a₂*c-a₁ ≠ 0)
    (h₁ : (2*x-1)*dx = 0) (h₂ : (2*y-1)*dy = 0)
    (h₃ : dZ = u*dx+v*(dX+dY))
    (h₄ : dl = u*dX+δ*(u*dZ-v*(dl+dn)))
    (h₅ : dn = u*dY-δ*(u*dZ-v*(dl+dn)))
    (h₆ : db₁ = u*dA₁) (h₇ : db₂ = u*dA₂)
    (h₈ : 2*(c-δ*u*x)*dX + 2*δ*(dx*(u*c)+x*dl) - δ^2*(u*dZ-v*(dl+dn))
      = dY-δ*u*dx)
    (h₉ : 2*(d+δ*u*x)*dY - 2*δ*(dx*(u*d)+x*dn) - δ^2*(u*dZ-v*(dl+dn))
      = a₁*(dX+δ*u*dx)+a₂*(dY-δ*u*dx)) :
    dx = 0 ∧ dy = 0 ∧ dX = 0 ∧ dY = 0 ∧ dZ = 0 ∧
    dl = 0 ∧ dn = 0 ∧ db₁ = u*dA₁ ∧ db₂ = u*dA₂ := by
  have hdx := (mul_eq_zero.mp h₁).resolve_left hx
  have hdy := (mul_eq_zero.mp h₂).resolve_left hy
  subst dx
  have hXi : u*dZ-v*(dl+dn) = 0 := by
    linear_combination u*h₃ - v*h₄ - v*h₅
  simp only [hXi,mul_zero,add_zero,sub_zero] at h₄ h₅ h₈ h₉
  rw [h₄] at h₈
  rw [h₅] at h₉
  obtain ⟨hdX,hdY⟩ := simple_digit (dc := dX) (dd := dY) hd hsimple
    (by linear_combination h₈) (by linear_combination h₉)
  simp [hdy,h₃,h₄,h₅,h₆,h₇,hdX,hdY]

/-- At h = 0, u = 1 the digit rows T_C² = u T_D and
T_D² = a₀ u² + a₁ u T_C + a₂ u T_D, the five linear lift rows,
and the Z² row force all the listed differentials to vanish.
No choice of a square root of −1 is needed. -/
theorem recover_infinite
    {v δ x c d Z a₁ a₂ dx dX dY dZ dl dn dA₁ dA₂ dV dW dH : L}
    (hx : 1-2*x ≠ 0) (hδ : δ ≠ 0)
    (hd : d = c^2) (hsimple : 4*c^3-2*a₂*c-a₁ ≠ 0)
    (h₁ : 2*c*dl = dn) (h₂ : 2*d*dn = a₁*dl+a₂*dn)
    (h₃ : 0 = dx+v*(dX+dY))
    (h₄ : 0 = dX+δ*(dZ-v*(dl+dn))) (h₅ : 0 = dY-δ*(dZ-v*(dl+dn)))
    (h₆ : 0 = dA₁) (h₇ : 0 = dA₂)
    (hV : dV = v*dY-δ*(v*dZ+(dl+dn))) (hW : dW = a₁*(-dx-dV)+a₂*dV)
    (hH : 2*δ*dH = dx*(c-d)-2*δ*(dZ-v*(dl+dn))+dV+dZ*(2*δ*x)+Z*(dY-dX)-dW)
    (hZ : 2*Z*dZ = dZ-v*(dl+dn)+2*dH-2*(c+d)*(dl+dn)) :
    dl = 0 ∧ dn = 0 ∧ dx = 0 ∧ dX = 0 ∧ dY = 0 ∧ dZ = 0 ∧ dA₁ = 0 ∧ dA₂ = 0 := by
  obtain ⟨hdl,hdn⟩ := simple_digit hd hsimple h₁ h₂
  subst dl dn
  simp only [add_zero,mul_zero,sub_zero] at h₄ h₅ hV hH hZ
  have hdx : dx = 0 := by linear_combination -h₃ + v*h₄ + v*h₅
  subst dx
  have hdV : dV = 0 := by linear_combination hV - v*h₅
  subst hdV
  simp only [neg_zero,sub_zero,mul_zero,add_zero] at hW
  subst dW
  have hdZ : dZ = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero hδ hx)
    linear_combination hH + δ*hZ + Z*h₄ - Z*h₅
  subst dZ
  simp only [mul_zero,add_zero,sub_zero] at h₄ h₅
  exact ⟨rfl,rfl,rfl,h₄.symm,h₅.symm,rfl,h₆.symm,h₇.symm⟩

#print axioms recover_finite
#print axioms recover_infinite

/-- The two L equations at infinity, after the previous reductions.
The leading diagonal at τ = 0 is (δ x (g₂-g₁)+ν(1+D), ν(2y-1)).
Here the binary coefficient sign denotes 2y-1. -/
theorem infinite_contact {τ : L} (hτ : Transcendental K τ)
    (dx sign B ν : K) (m₁ m₂ P : K[X])
    (hn : dx * m₁.eval 0 + ν * B ≠ 0) (hs : ν * sign ≠ 0)
    (hm₂ : m₂.eval 0 = 0) (hP : P.eval 0 = 0)
    (dy dR : L)
    (h₁ : (algebraMap K L dx * aeval τ m₁ + algebraMap K L ν * algebraMap K L B)*dy -
          algebraMap K L dx*dR = 0)
    (h₂ : (algebraMap K L dx * aeval τ m₂ - 2 * algebraMap K L ν * aeval τ P)*dy +
          algebraMap K L ν * algebraMap K L sign*dR = 0) :
    dy = 0 ∧ dR = 0 := by
  let M := (C dx * m₁ + C ν * C B)*(C ν * C sign) +
           C dx * (C dx*m₂ - 2 * C ν * P)
  have hM : aeval τ M ≠ 0 := by
    intro he
    have ht := congrArg (eval 0) (transcendental_iff.mp hτ M he)
    simp [M,hm₂,hP,hn,hs] at ht
  constructor
  · refine (mul_eq_zero.mp ?_).resolve_left hM
    simp only [M, map_mul, map_add, map_sub, aeval_C, map_ofNat]
    linear_combination (algebraMap K L ν * algebraMap K L sign)*h₁ + algebraMap K L dx*h₂
  · refine (mul_eq_zero.mp ?_).resolve_left hM
    simp only [M, map_mul, map_add, map_sub, aeval_C, map_ofNat]
    linear_combination
      (algebraMap K L dx * aeval τ m₁ + algebraMap K L ν * algebraMap K L B)*h₂ -
      (algebraMap K L dx * aeval τ m₂ - 2 * algebraMap K L ν * aeval τ P)*h₁

/-- At infinity, the two K equations on the remaining T-slots.
The extra coefficients from the y substitution and from W cancel. -/
theorem infinite_shape {gH fH B τ P dx m₁ m₂ ν dH dP : L}
    (det : 2*P*gH + B*τ*fH ≠ 0)
    (h₁ : gH*dH - B*dP - dx*m₁/ν*dP - m₁/ν*(-dx*dP) = 0)
    (h₂ : τ*fH*dH + 2*P*dP - dx*m₂/ν*dP - m₂/ν*(-dx*dP) = 0) :
    dH = 0 ∧ dP = 0 := by
  apply shape_derivatives det
  · linear_combination h₁
  · linear_combination h₂

#print axioms infinite_contact
#print axioms infinite_shape
end Closing.Analytic

/-! Polarization of the lifted equations in §§9–10. For a polynomial Q
of degree at most two on a line, Q(1)-Q(-1) is twice its first variation.
The factor two is retained throughout, so the identities are valid over
any field. The target application uses the complex numbers. -/
namespace Closing.Analytic
namespace Polar

variable {L : Type*} [Field L]

/-- Fixed contact labels. The symbols a,b denote A₁,A₂. -/
structure Contact (L : Type*) where
  δ : L
  ν : L
  x : L
  y : L
  c : L
  d : L
  a : L
  b : L
  P : L

/-- Coefficients of one plane equation: i,j are the two weights of F;
2w = λ₀(i+j). The y-dependent terms are y(α+β C+γ D). -/
structure Row (L : Type*) where
  i : L
  j : L
  w : L
  α : L
  β : L
  γ : L

/-- The seven lifted slots which can still vary after recovery. -/
structure Slice (L : Type*) where
  y : L
  a : L
  b : L
  R : L
  l : L
  n : L
  T : L

variable (p : Contact L) (g f : Row L)

def Row.m (r : Row L) := r.γ-r.β
def Row.n (r : Row L) (p : Contact L) := r.m-r.α-r.β*(p.c+p.d)

def Row.F (r : Row L) (a b : L) := r.i*a^2+r.j*b^2+2*r.w*a*b
def Row.A (r : Row L) (a b : L) := r.i*a+r.j*b

/-- h=1, after the nine recovery equations.
The variations of the lifted P slots are dP and u dP+ds. -/
def finite (u da db dP ds t : L) : Slice L :=
  ⟨p.y,p.a+t*da,p.b+t*db,p.P+p.ν*u*p.y+t*dP,
    u*p.a+t*(u*da), u*p.b+t*(u*db), u*p.P+t*(u*dP+ds)⟩

/-- h=0, u=1 after the first eliminations. -/
def infinity (dy dR dl dn dT t : L) : Slice L :=
  ⟨t*dy,0,0,p.ν*p.y+t*dR,p.a+t*dl,p.b+t*dn,p.P+t*dT⟩

/-- The following functions record the rows up to additive constants
along this slice. The x-rule terms and type-independent clock and digit
terms are constant since the fixed lifted entries are hx, X, Y, Z, T_C, T_D.
The y terms, A terms, P terms and W correction are all retained. -/
def rowL (h u : L) (z : Slice L) : L :=
  let X := h*p.c-p.δ*u*p.x
  let Y := h*p.d+p.δ*u*p.x
  g.F z.a z.b - 2*(X*g.A z.a z.b+p.δ*(h*p.x)*g.A z.l z.n)
    + z.y*(g.α*h+g.β*X+g.γ*Y)

def L₁ (h u : L) (z : Slice L) : L :=
  rowL p g h u z - (h*z.R-p.ν*u*z.y)
    - ((h*p.d+p.δ*u*p.x)*z.R-p.δ*(h*p.x)*z.T-p.ν*z.y*(u*p.d))

def L₂ (h u : L) (z : Slice L) : L :=
  rowL p f h u z + z.R^2 - 2*p.ν*z.y*z.T - p.ν*(u*z.R-h*z.T)

def W (h u : L) (z : Slice L) : L :=
  g.i*z.a*z.l+g.j*z.b*z.n+g.w*(z.a*z.n+z.b*z.l)
    - 2*(u*p.c)*g.A z.a z.b - (h+(h*p.d+p.δ*u*p.x))*z.T
    + z.y*(g.α*u+g.β*(u*p.c)+g.γ*(u*p.d))

/-- Multiplication by ν clears the denominator in the y-rule and in W. -/
def rowK (r : Row L) (h u : L) (z : Slice L) : L :=
  let X := h*p.c-p.δ*u*p.x
  let Y := h*p.d+p.δ*u*p.x
  p.ν*(r.F z.l z.n - 2*(u*p.c)*r.A z.l z.n)
    + r.α*(u*z.R-h*z.T)
    + r.β*(z.R*(u*p.c)-X*z.T)
    + r.γ*(z.R*(u*p.d)-Y*z.T) - r.m * W p g h u z

def νK₁ (h u : L) (z : Slice L) : L :=
  rowK p g g h u z - p.ν*(u+u*p.d)*z.T

def νK₂ (h u : L) (z : Slice L) : L :=
  rowK p g f h u z + p.ν*z.T^2

def dB (da db : L) : L :=
  2*(g.i*p.a*da+g.j*p.b*db+g.w*(p.a*db+p.b*da)) - 2*p.c*g.A da db
def dG₁ (da db dP : L) : L := dB p g da db - (1+p.d)*dP
def dG₂ (da db dP : L) : L := dB p f da db + 2*p.P*dP

def pol (Q : Slice L → L) (line : L → Slice L) : L :=
  Q (line 1) - Q (line (-1))

theorem finite_L₁ (u da db dP ds : L) :
    pol (L₁ p g 1 u) (finite p u da db dP ds) =
    2*(dG₁ p g da db dP+p.δ*p.x*ds) := by
  unfold pol L₁ rowL finite dG₁ dB Row.F Row.A
  dsimp
  ring

theorem finite_L₂ (u da db dP ds : L) :
    pol (L₂ p f 1 u) (finite p u da db dP ds) =
    2*(dG₂ p f da db dP+p.ν*(1-2*p.y)*ds) := by
  unfold pol L₂ rowL finite dG₂ dB Row.F Row.A
  dsimp
  ring

theorem finite_K₁ (u da db dP ds : L) :
    pol (νK₁ p g 1 u) (finite p u da db dP ds) =
    2*(p.ν*u^2*dG₁ p g da db dP - g.m*u*dG₁ p g da db dP +
      (g.n p-p.ν*u*(1+p.d))*ds) := by
  unfold pol νK₁ rowK W finite dG₁ dB Row.F Row.A Row.n Row.m
  dsimp
  ring

theorem finite_K₂ (u da db dP ds : L) :
    pol (νK₂ p g f 1 u) (finite p u da db dP ds) =
    2*(p.ν*u^2*dG₂ p f da db dP - f.m*u*dG₁ p g da db dP +
      (f.n p+2*p.ν*u*p.P)*ds) := by
  unfold pol νK₂ rowK W finite dG₁ dG₂ dB Row.F Row.A Row.n Row.m
  dsimp
  ring

theorem infinity_L₁ (dy dR dl dn dT : L) :
    pol (L₁ p g 0 1) (infinity p dy dR dl dn dT) =
    2*((p.δ*p.x*g.m+p.ν*(1+p.d))*dy - p.δ*p.x*dR) := by
  unfold pol L₁ rowL infinity Row.F Row.A Row.m
  dsimp
  ring

theorem infinity_L₂ (dy dR dl dn dT : L) :
    pol (L₂ p f 0 1) (infinity p dy dR dl dn dT) =
    2*((p.δ*p.x*f.m-2*p.ν*p.P)*dy + p.ν*(2*p.y-1)*dR) := by
  unfold pol L₂ rowL infinity Row.F Row.A Row.m
  dsimp
  ring

theorem infinity_K₁ (dl dn dT : L) :
    pol (νK₁ p g 0 1) (infinity p 0 0 dl dn dT) =
    2*(p.ν*dG₁ p g dl dn dT) := by
  unfold pol νK₁ rowK W infinity dG₁ dB Row.F Row.A Row.m
  dsimp
  ring

theorem infinity_K₂ (dl dn dT : L) :
    pol (νK₂ p g f 0 1) (infinity p 0 0 dl dn dT) =
    2*(p.ν*dG₂ p f dl dn dT) := by
  unfold pol νK₂ rowK W infinity dG₂ dB Row.F Row.A Row.m
  dsimp
  ring

#print axioms finite_L₁
#print axioms finite_L₂
#print axioms finite_K₁
#print axioms finite_K₂
#print axioms infinity_L₁
#print axioms infinity_L₂
#print axioms infinity_K₁
#print axioms infinity_K₂

/-- The clock coordinates stay fixed. The entries of U are unpacked
using capital X,Y,Z, C,D for T_C,T_D, a,b for hA, l,n for T_A. -/
structure Lift (L : Type*) where
  x : L
  y : L
  X : L
  Y : L
  a : L
  b : L
  R : L
  Z : L
  C : L
  D : L
  l : L
  n : L
  T : L

def line (h u v : L) (d : Lift L) (t : L) : Lift L :=
  ⟨h*p.x+t*d.x,h*p.y+t*d.y,
   h*p.c-p.δ*u*p.x+t*d.X, h*p.d+p.δ*u*p.x+t*d.Y,
   h*p.a+t*d.a,h*p.b+t*d.b,h*p.P+p.ν*u*p.y+t*d.R,
   u*p.x+v*(p.c+p.d)+t*d.Z, u*p.c+t*d.C,u*p.d+t*d.D,
   u*p.a+t*d.l, u*p.b+t*d.n,u*p.P+t*d.T⟩

def diff (h u v : L) (d : Lift L) (Q : Lift L → L) : L :=
  Q (line p h u v d 1) - Q (line p h u v d (-1))

def Xi (u v : L) (z : Lift L) := u*z.Z-v*(z.C+z.D)

def V (h u v : L) (z : Lift L) :=
  v*z.Y-p.δ*(v*z.Z-h*(z.X+z.Y)+u*(z.C+z.D))

def Wa (a₀ a₁ a₂ h u v : L) (z : Lift L) :=
  a₀*h*v+a₁*(h*z.Z-u*z.x-V p h u v z)+a₂*V p h u v z

/-- The last auxiliary equation multiplied by δ to clear denominators. -/
def aux (a₀ a₁ a₂ h u v : L) (z : Lift L) :=
  p.δ*(z.Z^2-Xi u v z-(z.X+z.Y)^2+(z.C+z.D)^2) -
    (z.x*(z.C-z.D)-2*p.δ*Xi u v z+V p h u v z+z.Z*(z.Y-z.X)-Wa p a₀ a₁ a₂ h u v z)

theorem recovery_polarizations (a₀ a₁ a₂ h u v : L) (d : Lift L) :
    let D := diff p h u v d
    D (fun z => z.x^2-h*z.x) = 2*(h*(2*p.x-1)*d.x) ∧
    D (fun z => z.y^2-h*z.y) = 2*(h*(2*p.y-1)*d.y) ∧
    D (fun z => h*z.Z-u*z.x-v*(z.X+z.Y)) = 2*(h*d.Z-(u*d.x+v*(d.X+d.Y))) ∧
    D (fun z => h*z.C-u*z.X-p.δ*Xi u v z) = 2*(h*d.C-(u*d.X+p.δ*Xi u v d)) ∧
    D (fun z => h*z.D-u*z.Y+p.δ*Xi u v z) = 2*(h*d.D-(u*d.Y-p.δ*Xi u v d)) ∧
    D (fun z => h*z.l-u*z.a) = 2*(h*d.l-u*d.a) ∧
    D (fun z => h*z.n-u*z.b) = 2*(h*d.n-u*d.b) ∧
    D (fun z => z.X^2 + 2*p.δ*z.x*z.C - p.δ^2*Xi u v z - (h*z.Y-p.δ*u*z.x))
      = 2*(2*(h*p.c-p.δ*u*p.x)*d.X + 2*p.δ*(d.x*(u*p.c)+h*p.x*d.C)
        - p.δ^2*Xi u v d - (h*d.Y-p.δ*u*d.x)) ∧
    D (fun z => z.Y^2 - 2*p.δ*z.x*z.D - p.δ^2*Xi u v z -
        (a₀*h^2+a₁*(h*z.X+p.δ*u*z.x)+a₂*(h*z.Y-p.δ*u*z.x)))
      = 2*(2*(h*p.d+p.δ*u*p.x)*d.Y - 2*p.δ*(d.x*(u*p.d)+h*p.x*d.D)
        - p.δ^2*Xi u v d - (a₁*(h*d.X+p.δ*u*d.x)+a₂*(h*d.Y-p.δ*u*d.x))) ∧
    D (fun z => z.C^2-u*z.D) = 2*(2*u*p.c*d.C-u*d.D) ∧
    D (fun z => z.D^2-(a₀*u^2+a₁*u*z.C+a₂*u*z.D)) =
      2*(2*u*p.d*d.D-(a₁*u*d.C+a₂*u*d.D)) := by
  dsimp only [diff,line,Xi]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem auxiliary_polarization (a₀ a₁ a₂ v : L) (d : Lift L) :
    let Z := p.x+v*(p.c+p.d)
    let dV := v*d.Y-p.δ*(v*d.Z+(d.C+d.D))
    let dW := a₁*(-d.x-dV)+a₂*dV
    let twoδdH := d.x*(p.c-p.d)-2*p.δ*(d.Z-v*(d.C+d.D))+dV+
      d.Z*(2*p.δ*p.x)+Z*(d.Y-d.X)-dW
    diff p 0 1 v d (aux p a₀ a₁ a₂ 0 1 v) =
      2*(p.δ*(2*Z*d.Z-(d.Z-v*(d.C+d.D))+2*(p.c+p.d)*(d.C+d.D)) - twoδdH) := by
  dsimp only [diff,line,aux,Xi,Wa,V]
  ring

#print axioms recovery_polarizations
#print axioms auxiliary_polarization
end Polar
end Closing.Analytic

/-! Rank at finite directions and at infinity: join the polarizations
and elimination arguments. All genericity hypotheses are listed explicitly. -/
namespace Closing.Analytic.Polar
open Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {p : Contact L} {g f : Row L}

structure Generic (K : Type*) [Field K] [Algebra K L]
    (p : Contact L) (g f : Row L) where
  τ : L
  hτ : Transcendental K τ
  dx : K
  sign : K
  B : K
  ν : K
  m₁ : K[X]
  m₂ : K[X]
  n₁ : K[X]
  n₂ : K[X]
  P : K[X]
  hdx : p.δ*p.x = algebraMap K L dx
  hsign : 1-2*p.y = algebraMap K L sign
  hB : 1+p.d = algebraMap K L B
  hν : p.ν = algebraMap K L ν
  hm₁ : g.m = aeval τ m₁
  hm₂ : f.m = aeval τ m₂
  hn₁ : g.n p = aeval τ n₁
  hn₂ : f.n p = aeval τ n₂
  hP : p.P = aeval τ P
  νnz : ν ≠ 0
  snz : sign ≠ 0
  n₁nz : n₁.eval 0 ≠ 0
  m₂zero : m₂.eval 0 = 0
  n₂zero : n₂.eval 0 = 0
  Pzero : P.eval 0 = 0
  diag : dx*m₁.eval 0+ν*B ≠ 0

structure Shape (p : Contact L) (g f : Row L) (τ : L) where
  r : L
  s : L
  transverse : L → L → L
  gH : L
  fH : L
  gEq : ∀ a b : L, dB p g a b = gH * transverse a b
  fEq : ∀ a b : L, dB p f a b = τ * fH * transverse a b
  slope : 2*p.P*gH+(1+p.d)*τ*fH ≠ 0
  line : ∀ a b : L, transverse a b = 0 ↔ ∃ t : L, a=t*r ∧ b=t*s

def zeroRows (p : Contact L) (g f : Row L) (h u : L) (w : L → Slice L) : Prop :=
  pol (L₁ p g h u) w = 0 ∧ pol (L₂ p f h u) w = 0 ∧
  pol (νK₁ p g h u) w = 0 ∧ pol (νK₂ p g f h u) w = 0

theorem kernel_finite (htwo : (2:L) ≠ 0) (a : Generic K p g f) (s : Shape p g f a.τ)
    (u da db dP ds : L) :
    zeroRows p g f 1 u (finite p u da db dP ds) ↔
      (∃ t : L, da=t*s.r ∧ db=t*s.s) ∧ dP = 0 ∧ ds = 0 := by
  have det := s.slope
  rw [a.hB,a.hP] at det
  have h := finite_contact a.hτ a.dx a.sign a.B a.ν a.m₁ a.m₂ a.n₁ a.n₂ a.P
    a.νnz a.snz a.n₁nz a.m₂zero a.n₂zero a.Pzero u s.gH s.fH (s.transverse da db) dP ds det
  rw [zeroRows,finite_L₁,finite_L₂,finite_K₁,finite_K₂,←s.line]
  simp only [mul_eq_zero,htwo, false_or] -- split the four outer twos
  simpa only [fourRows,dG₁,dG₂,s.gEq,s.fEq,a.hdx,a.hsign,a.hB,a.hν,
    a.hm₁,a.hm₂,a.hn₁,a.hn₂,a.hP,mul_eq_zero,htwo,false_or] using h

theorem kernel_infinite (htwo : (2:L) ≠ 0) (a : Generic K p g f) (s : Shape p g f a.τ)
    (dy dR dl dn dT : L)
    (hz : zeroRows p g f 0 1 (infinity p dy dR dl dn dT)) :
    dy = 0 ∧ dR = 0 ∧ (∃ t : L, dl=t*s.r ∧ dn=t*s.s) ∧ dT = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hz
  rw [infinity_L₁] at h₁
  rw [infinity_L₂] at h₂
  have e₁ := (mul_eq_zero.mp h₁).resolve_left htwo
  have e₂ := (mul_eq_zero.mp h₂).resolve_left htwo
  rw [a.hdx,a.hν,a.hm₁,a.hB] at e₁
  have hsy : 2*p.y-1 = algebraMap K L (-a.sign) := by rw [map_neg, ←a.hsign, neg_sub]
  rw [a.hdx,a.hν,a.hm₂,a.hP,hsy] at e₂
  obtain ⟨hy,hR⟩ := infinite_contact a.hτ a.dx (-a.sign) a.B a.ν a.m₁ a.m₂ a.P
    a.diag (mul_ne_zero a.νnz (neg_ne_zero.mpr a.snz)) a.m₂zero a.Pzero dy dR e₁ e₂
  subst dy dR
  rw [infinity_K₁] at h₃
  rw [infinity_K₂] at h₄
  have hν : p.ν ≠ 0 := by
    rw [a.hν]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr a.νnz
  have e₃ := (mul_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left htwo)).resolve_left hν
  have e₄ := (mul_eq_zero.mp ((mul_eq_zero.mp h₄).resolve_left htwo)).resolve_left hν
  rw [dG₁,s.gEq] at e₃
  rw [dG₂,s.fEq] at e₄
  obtain ⟨htr,hT⟩ := shape_derivatives s.slope e₃ e₄
  exact ⟨rfl,rfl,(s.line dl dn).mp htr,hT⟩

#print axioms kernel_finite
#print axioms kernel_infinite

/-- Coefficients of y(bD+t(1+2D+a₀+a₁C+a₂D)) in an equation
whose A weights are i,j and whose mixed coefficient is 2w. -/
def yrow (i j w b t a₀ a₁ a₂ : L) : Row L :=
  ⟨i,j,w,t*(1+a₀),t*a₁,b+t*(2+a₂)⟩

/-- Concrete parameter formulas for the genericity hypothesis.
dx = δx, sign = 1-2y, B = 1+D, M = C+D, Gdiff = g₂-g₁. -/
noncomputable def generic_of_parameters (τ : L) (hτ : Transcendental K τ)
    (dx sign B ν M Gdiff a₀ a₁ a₂ π π₀ π₂ : K)
    (hdx : p.δ*p.x = algebraMap K L dx)
    (hsign : 1-2*p.y = algebraMap K L sign)
    (hB : 1+p.d = algebraMap K L B)
    (hM : p.c+p.d = algebraMap K L M)
    (hν : p.ν = algebraMap K L ν)
    (hP : p.P = τ * algebraMap K L π * algebraMap K L B)
    (hνnz : ν ≠ 0) (hsnz : sign ≠ 0) (hg : Gdiff ≠ 0)
    (hdiag : dx*Gdiff+ν*B ≠ 0)
    (hgRow : g = yrow g.i g.j g.w (algebraMap K L Gdiff)
      (τ*(algebraMap K L π₂-algebraMap K L π₀))
      (algebraMap K L a₀) (algebraMap K L a₁) (algebraMap K L a₂))
    (hfRow : f = yrow f.i f.j f.w (-τ)
      (τ^2*(algebraMap K L π₀^2-algebraMap K L π₂^2))
      (algebraMap K L a₀) (algebraMap K L a₁) (algebraMap K L a₂)) :
    Generic K p g f := by
  let t₁ := X * C (π₂ - π₀)
  let t₂ := X^2 * C (π₀^2 - π₂^2)
  refine ⟨τ,hτ,dx,sign,B,ν,yM a₁ a₂ (C Gdiff) t₁,yM a₁ a₂ (-X) t₂,
    yN a₀ a₁ a₂ M (C Gdiff) t₁,yN a₀ a₁ a₂ M (-X) t₂,X*C π*C B,hdx,hsign,hB,hν,
    ?_,?_,?_,?_,?_,hνnz,hsnz,?_,?_,?_,?_,?_⟩
  · rw [hgRow]
    simp [map_ofNat,yM,t₁,yrow,Row.m]; ring
  · rw [hfRow]
    simp [map_ofNat,yM,t₂,yrow,Row.m]; ring
  · rw [hgRow]
    simp [map_ofNat,yM,yN,t₁,yrow,Row.m,Row.n,hM]; ring
  · rw [hfRow]
    simp [map_ofNat,yM,yN,t₂,yrow,Row.m,Row.n,hM]; ring
  · rw [hP, map_mul, map_mul, aeval_X, aeval_C, aeval_C]
  · simp [yN,yM,t₁,hg]
  · simp [yM,t₂]
  · simp [yM,yN,t₂]
  · simp
  · simp [yM,t₁,hdiag]

/-- Choice of transverse direction for type zero: dot A₂. -/
def shape_zero (τ lam G : L)
    (ha : p.a = p.c) (hb : p.b = 0)
    (hG₁ : g.i = 1) (hG₂ : g.j = G) (hG₃ : 2*g.w = lam*(1+G))
    (hF₁ : f.i = τ) (hF₂ : f.j = 0) (hF₃ : 2*f.w = lam*τ)
    (hP : 2*p.P = -τ*(1+p.d))
    (hreg : τ*(1+p.d)*p.c*G*(2-lam) ≠ 0) :
    Shape p g f τ := by
  refine ⟨1,0,fun _ b => b,p.c*(lam*(1+G)-2*G),p.c*lam,?_,?_,?_,?_⟩
  · intro a b
    unfold dB Row.A
    rw [ha,hb,hG₁,hG₂]
    linear_combination p.c*b*hG₃
  · intro a b
    unfold dB Row.A
    rw [ha,hb,hF₁,hF₂]
    linear_combination p.c*b*hF₃
  · rw [hP]
    convert hreg using 1
    ring
  · intro a b
    simp

/-- Choice of transverse direction for type two: dot A₁. -/
def shape_two (τ lam G : L)
    (ha : p.a = 0) (hb : p.b = p.c)
    (hG₁ : g.i = 1) (hG₂ : g.j = G) (hG₃ : 2*g.w = lam*(1+G))
    (hF₁ : f.i = τ) (hF₂ : f.j = 0) (hF₃ : 2*f.w = lam*τ)
    (hP : p.P = 0) (hreg : τ*(1+p.d)*p.c*(lam-2) ≠ 0) :
    Shape p g f τ := by
  refine ⟨0,1,fun a _ => a,p.c*(lam*(1+G)-2),p.c*(lam-2),?_,?_,?_,?_⟩
  · intro a b
    unfold dB Row.A
    rw [ha,hb,hG₁,hG₂]
    linear_combination p.c*a*hG₃
  · intro a b
    unfold dB Row.A
    rw [ha,hb,hF₁,hF₂]
    linear_combination p.c*a*hF₃
  · rw [hP]
    convert hreg using 1
    ring
  · intro a b
    simp

/-- Choice of transverse direction for type one: dot A₂ - dot A₁.
Here r = (1+lam)⁻¹. The tangent is generated by (1,1). -/
def shape_one (τ lam G r : L)
    (ha : p.a = p.c*r) (hb : p.b = p.c*r) (hr : (1+lam)*r = 1)
    (hG₁ : g.i = 1) (hG₂ : g.j = G) (hG₃ : 2*g.w = lam*(1+G))
    (hF₁ : f.i = τ) (hF₂ : f.j = 0) (hF₃ : 2*f.w = lam*τ)
    (hP : (1+G)*(2*p.P) = -τ*(1+p.d))
    (hreg : τ*(1+p.d)*p.c*lam*r*2*G ≠ 0) :
    Shape p g f τ := by
  refine ⟨1,1,fun a b => b-a,p.c*lam*r*(1-G),p.c*lam*r,?_,?_,?_,?_⟩
  · intro a b
    unfold dB Row.A
    rw [ha,hb,hG₁,hG₂]
    linear_combination p.c*r*(a+b)*hG₃ + 2*p.c*(a+G*b)*hr
  · intro a b
    unfold dB Row.A
    rw [ha,hb,hF₁,hF₂]
    linear_combination p.c*r*(a+b)*hF₃ + 2*p.c*τ*a*hr
  · intro hd
    apply hreg
    linear_combination (1+G)*hd - (p.c*lam*r*(1-G))*hP
  · intro a b
    simp [sub_eq_zero]

#print axioms generic_of_parameters
#print axioms shape_zero
#print axioms shape_one
#print axioms shape_two

def Lift.slice (v : Lift L) : Slice L := ⟨v.y,v.a,v.b,v.R,v.l,v.n,v.T⟩

/-- The polar equations of the first nine rows and the three auxiliary rows. -/
def Recovery (p : Contact L) (a₀ a₁ a₂ h u v : L) (d : Lift L) : Prop :=
  let D := diff p h u v d
  D (fun z => z.x^2-h*z.x) = 0 ∧
  D (fun z => z.y^2-h*z.y) = 0 ∧
  D (fun z => h*z.Z-u*z.x-v*(z.X+z.Y)) = 0 ∧
  D (fun z => h*z.C-u*z.X-p.δ*Xi u v z) = 0 ∧
  D (fun z => h*z.D-u*z.Y+p.δ*Xi u v z) = 0 ∧
  D (fun z => h*z.l-u*z.a) = 0 ∧
  D (fun z => h*z.n-u*z.b) = 0 ∧
  D (fun z => z.X^2 + 2*p.δ*z.x*z.C - p.δ^2*Xi u v z - (h*z.Y-p.δ*u*z.x)) = 0 ∧
  D (fun z => z.Y^2 - 2*p.δ*z.x*z.D - p.δ^2*Xi u v z -
      (a₀*h^2+a₁*(h*z.X+p.δ*u*z.x)+a₂*(h*z.Y-p.δ*u*z.x))) = 0 ∧
  D (fun z => z.C^2-u*z.D) = 0 ∧
  D (fun z => z.D^2-(a₀*u^2+a₁*u*z.C+a₂*u*z.D)) = 0 ∧
  D (aux p a₀ a₁ a₂ h u v) = 0

def tangent (h u r s t : L) : Lift L :=
  ⟨0,0,0,0,h*(t*r),h*(t*s),0,0,0,0,u*(t*r),u*(t*s),0⟩

theorem lifted_kernel_finite (htwo : (2:L) ≠ 0) (a : Generic K p g f) (s : Shape p g f a.τ)
    (a₀ a₁ a₂ u v : L) (d : Lift L)
    (hx : 2*p.x-1 ≠ 0) (hy : 2*p.y-1 ≠ 0)
    (hd : p.d = p.c^2) (hsimple : 4*p.c^3-2*a₂*p.c-a₁ ≠ 0)
    (hr : Recovery p a₀ a₁ a₂ 1 u v d)
    (hz : zeroRows p g f 1 u (fun t => (line p 1 u v d t).slice)) :
    ∃ t : L, d = tangent 1 u s.r s.s t := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉,_,_⟩ := recovery_polarizations p a₀ a₁ a₂ 1 u v d
  unfold Recovery at hr
  dsimp only at hr
  rw [e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉] at hr
  have ht : ∀ x : L, 2*x = 0 ↔ x=0 := fun x => by simp [mul_eq_zero,htwo]
  simp only [ht, one_mul, sub_eq_zero, Xi] at hr
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,_⟩ := hr
  obtain ⟨dx,dy,dX,dY,dZ,dl,dn,da,db⟩ :=
    recover_finite hx hy hd hsimple h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have heq : (fun t => (line p 1 u v d t).slice) =
      finite p u d.a d.b d.R (d.T-u*d.R) := by
    funext t
    simp [Lift.slice,line,finite,da,db,dy]
  rw [heq] at hz
  obtain ⟨⟨t,hda,hdb⟩,hR,hT⟩ := (kernel_finite htwo a s u d.a d.b d.R (d.T-u*d.R)).mp hz
  have hT' : d.T = 0 := by simpa [hR] using hT
  use t
  calc
    d = ⟨d.x,d.y,d.X,d.Y,d.a,d.b,d.R,d.Z,d.C,d.D,d.l,d.n,d.T⟩ := rfl
    _ = _ := by simp only [dx,dy,dX,dY,dZ,dl,dn,da,db,hda,hdb,hR,hT',tangent,one_mul]

theorem lifted_kernel_infinite (htwo : (2:L) ≠ 0) (a : Generic K p g f) (s : Shape p g f a.τ)
    (a₀ a₁ a₂ v : L) (d : Lift L)
    (hx : 1-2*p.x ≠ 0) (hδ : p.δ ≠ 0)
    (hd : p.d = p.c^2) (hsimple : 4*p.c^3-2*a₂*p.c-a₁ ≠ 0)
    (hr : Recovery p a₀ a₁ a₂ 0 1 v d)
    (hz : zeroRows p g f 0 1 (fun t => (line p 0 1 v d t).slice)) :
    ∃ t : L, d = tangent 0 1 s.r s.s t := by
  obtain ⟨_,_,e₃,e₄,e₅,e₆,e₇,_,_,e₁,e₂⟩ := recovery_polarizations p a₀ a₁ a₂ 0 1 v d
  have e₈ := auxiliary_polarization p a₀ a₁ a₂ v d
  unfold Recovery at hr
  dsimp only at hr
  rw [e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈] at hr
  have ht : ∀ x : L, 2*x = 0 ↔ x=0 := fun x => by simp [mul_eq_zero,htwo]
  simp only [ht,one_mul,mul_one,zero_mul,sub_eq_zero,Xi] at hr
  obtain ⟨_,_,h₃,h₄,h₅,h₆,h₇,_,_,h₁,h₂,h₈⟩ := hr
  let Z := p.x+v*(p.c+p.d)
  let E := 2*Z*d.Z-(d.Z-v*(d.C+d.D))+2*(p.c+p.d)*(d.C+d.D)
  have eE : 2*(E/2) = E := mul_div_cancel₀ _ htwo
  have hZ : 2*Z*d.Z = d.Z-v*(d.C+d.D)+2*(E/2)-2*(p.c+p.d)*(d.C+d.D) := by
    rw [eE]
    unfold E
    ring
  obtain ⟨dl,dn,dx,dX,dY,dZ,da,db⟩ := recover_infinite hx hδ hd hsimple h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rfl rfl (by rw [mul_comm 2 p.δ,mul_assoc,eE]; rw [mul_comm 2 p.δ] at h₈; exact h₈) hZ
  have heq : (fun t => (line p 0 1 v d t).slice) =
      infinity p d.y d.R d.l d.n d.T := by
    funext t
    simp [Lift.slice,line,infinity,da,db]
  rw [heq] at hz
  obtain ⟨dy,hR,⟨t,hda,hdb⟩,hT⟩ := kernel_infinite htwo a s d.y d.R d.l d.n d.T hz
  use t
  calc
    d = ⟨d.x,d.y,d.X,d.Y,d.a,d.b,d.R,d.Z,d.C,d.D,d.l,d.n,d.T⟩ := rfl
    _ = _ := by simp only [dx,dy,dX,dY,dZ,dl,dn,da,db,hda,hdb,hR,hT,tangent,one_mul,zero_mul]

#print axioms lifted_kernel_finite
#print axioms lifted_kernel_infinite

/-- The remaining six rows: clock, xy, three minors, final quadric.
We multiply the last row by δ and write δI=h T_D−X T_C,
δJ=Y T_C−X T_D. -/
def extraRows (p : Contact L) (a₀ a₁ a₂ h u v : L) (d : Lift L) : Prop :=
  let D := diff p h u v d
  D (fun _ => h^2-u^2-v^2) = 0 ∧
  D (fun z => z.x*z.y) = 0 ∧
  D (fun z => (z.X+z.Y)*z.l-(z.C+z.D)*z.a) = 0 ∧
  D (fun z => (z.X+z.Y)*z.n-(z.C+z.D)*z.b) = 0 ∧
  D (fun z => z.a*z.n-z.b*z.l) = 0 ∧
  D (fun z => p.δ*z.Z*(z.C-z.D)-2*(h*z.D-z.X*z.C)+(z.Y*z.C-z.X*z.D)-
      p.δ*v*((1-a₂)*z.D-a₁*z.C-a₀*u)) = 0

/-- The 12 recovery and auxiliary rows are solved first. Once these give
zero variations of hx,X,Y,Z,T_C,T_D, the four rows reduce to the slice
above. Six additional constraints complete the list. -/
def kernelRows (p : Contact L) (g f : Row L) (a₀ a₁ a₂ h u v : L) (d : Lift L) : Prop :=
  Recovery p a₀ a₁ a₂ h u v d ∧
  zeroRows p g f h u (fun t => (line p h u v d t).slice) ∧
  extraRows p a₀ a₁ a₂ h u v d

theorem tangent_recovery (p : Contact L) (a₀ a₁ a₂ h u v r s t : L) :
    Recovery p a₀ a₁ a₂ h u v (tangent h u r s t) ∧
    extraRows p a₀ a₁ a₂ h u v (tangent h u r s t) := by
  dsimp only [Recovery,extraRows,diff,tangent,line,aux,Xi,Wa,V]
  simp only [mul_zero,add_zero,sub_self,true_and]
  repeat' apply And.intro
  all_goals first | trivial | ring

theorem tangent_zeroRows (p : Contact L) (g f : Row L) (h u v a b : L)
    (hg : dB p g a b = 0) (hf : dB p f a b = 0) :
    zeroRows p g f h u (fun t => (line p h u v (tangent h u a b 1) t).slice) := by
  unfold dB Row.A at hg hf
  dsimp only [zeroRows,pol,L₁,L₂,νK₁,νK₂,rowL,rowK,W,line,Lift.slice,tangent,Row.F,Row.A]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination 2*h^2*hg
  · linear_combination 2*h^2*hf
  · linear_combination 2*(p.ν*u^2-g.m*h*u)*hg
  · linear_combination 2*p.ν*u^2*hf - 2*f.m*h*u*hg

theorem tangent_in_kernel {τ : L} (s : Shape p g f τ) (a₀ a₁ a₂ h u v t : L) :
    kernelRows p g f a₀ a₁ a₂ h u v (tangent h u s.r s.s t) := by
  obtain ⟨r,e⟩ := tangent_recovery p a₀ a₁ a₂ h u v s.r s.s t
  refine ⟨r,?_,e⟩
  have hz := (s.line (t*s.r) (t*s.s)).mpr ⟨t,rfl,rfl⟩
  have h₁ : dB p g (t*s.r) (t*s.s) = 0 := by rw [s.gEq,hz,mul_zero]
  have h₂ : dB p f (t*s.r) (t*s.s) = 0 := by rw [s.fEq,hz,mul_zero]
  simpa only [tangent,one_mul] using tangent_zeroRows p g f h u v _ _ h₁ h₂

theorem full_kernel_finite (htwo : (2:L) ≠ 0) (a : Generic K p g f) (s : Shape p g f a.τ)
    (a₀ a₁ a₂ u v : L) (d : Lift L)
    (hx : 2*p.x-1 ≠ 0) (hy : 2*p.y-1 ≠ 0)
    (hd : p.d = p.c^2) (hsimple : 4*p.c^3-2*a₂*p.c-a₁ ≠ 0) :
    kernelRows p g f a₀ a₁ a₂ 1 u v d ↔ ∃ t : L, d = tangent 1 u s.r s.s t := by
  constructor
  · rintro ⟨hr,hz,_⟩
    exact lifted_kernel_finite htwo a s a₀ a₁ a₂ u v d hx hy hd hsimple hr hz
  · rintro ⟨t,rfl⟩
    exact tangent_in_kernel s a₀ a₁ a₂ 1 u v t

theorem full_kernel_infinite (htwo : (2:L) ≠ 0) (a : Generic K p g f) (s : Shape p g f a.τ)
    (a₀ a₁ a₂ v : L) (d : Lift L)
    (hx : 1-2*p.x ≠ 0) (hδ : p.δ ≠ 0)
    (hd : p.d = p.c^2) (hsimple : 4*p.c^3-2*a₂*p.c-a₁ ≠ 0) :
    kernelRows p g f a₀ a₁ a₂ 0 1 v d ↔ ∃ t : L, d = tangent 0 1 s.r s.s t := by
  constructor
  · rintro ⟨hr,hz,_⟩
    exact lifted_kernel_infinite htwo a s a₀ a₁ a₂ v d hx hδ hd hsimple hr hz
  · rintro ⟨t,rfl⟩
    exact tangent_in_kernel s a₀ a₁ a₂ 0 1 v t

#print axioms tangent_in_kernel
#print axioms full_kernel_finite
#print axioms full_kernel_infinite

/-- Six coordinates of the output at (1,0,1), with the two digit-lift
rows added. One of the two A minors suffices. -/
def projection (p : Contact L) (d : Lift L) : L × L × L × L × L × L :=
  let D := diff p 1 0 1 d
  (D (fun z => z.x^2-z.x),D (fun z => z.y^2-z.y),D (fun z => z.x*z.y),
   D (fun z => z.l),D (fun z => z.C-p.δ*Xi 0 1 z)+D (fun z => z.D+p.δ*Xi 0 1 z),
   D (fun z => (z.X+z.Y)*z.l-(z.C+z.D)*z.a))

theorem projection_formula (p : Contact L) (d : Lift L) :
    projection p d = (2*((2*p.x-1)*d.x),2*((2*p.y-1)*d.y),
      2*(p.y*d.x+p.x*d.y),2*d.l,2*(d.C+d.D),2*((p.c+p.d)*d.l-p.a*(d.C+d.D))) := by
  dsimp only [projection,diff,line,Xi]
  simp only [Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem projection_unique {p q : Contact L} (htwo : (2:L) ≠ 0)
    (hp : p.x*p.y=0) (hq : q.x*q.y=0)
    (hx : 2*p.x-1 ≠ 0) (hy : 2*p.y-1 ≠ 0)
    (h : ∀ d, ∃ e, projection p d = projection q e) :
    p.x = q.x ∧ p.y = q.y ∧ p.c+p.d = q.c+q.d := by
  have binary (a b : L) :
      (q.y-p.y)*(2*p.x-1)*a + (q.x-p.x)*(2*p.y-1)*b = 0 := by
    obtain ⟨e,he⟩ := h ⟨a,b,0,0,0,0,0,0,0,0,0,0,0⟩
    rw [projection_formula,projection_formula] at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h₁,h₂,h₃,_⟩ := he
    refine (mul_eq_zero.mp ?_).resolve_left htwo
    linear_combination q.y*h₁ + q.x*h₂ + h₃ + 4*(e.x+e.y)*hq - 4*(a+b)*hp
  have h₁ := binary 0 1
  have h₂ := binary 1 0
  simp only [mul_zero,mul_one,zero_add,add_zero] at h₁ h₂
  refine ⟨(sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right hy)).symm,
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hx)).symm,?_⟩
  obtain ⟨e,he⟩ := h ⟨0,0,0,0,0,0,0,0,0,0,1,0,0⟩
  rw [projection_formula,projection_formula] at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨_,_,_,h₄,h₅,h₆⟩ := he
  apply mul_left_cancel₀ htwo
  linear_combination h₆ - (q.c+q.d)*h₄ + q.a*h₅

/-- Any two full derivative maps with these six projected rows
have distinct images when the labels or the sums C+D differ. -/
theorem distinct_images {Y : Type*} {p q : Contact L} (htwo : (2:L) ≠ 0)
    (hp : p.x*p.y=0) (hq : q.x*q.y=0)
    (hx : 2*p.x-1 ≠ 0) (hy : 2*p.y-1 ≠ 0)
    (hne : p.x ≠ q.x ∨ p.y ≠ q.y ∨ p.c+p.d ≠ q.c+q.d)
    (D₁ D₂ : Lift L → Y) (pr : Y → L × L × L × L × L × L)
    (h₁ : ∀ d, pr (D₁ d) = projection p d)
    (h₂ : ∀ d, pr (D₂ d) = projection q d) :
    Set.range D₁ ≠ Set.range D₂ := by
  intro h
  have same (d : Lift L) : ∃ e, projection p d = projection q e := by
    have hd : D₁ d ∈ Set.range D₂ := h ▸ Set.mem_range_self d
    obtain ⟨e,he⟩ := hd
    exact ⟨e,by rw [←h₁,←h₂,he]⟩
  obtain ⟨ha,hb,hc⟩ := projection_unique htwo hp hq hx hy same
  exact hne.elim (fun h => h ha) (fun h => h.elim (fun u => u hb) (fun u => u hc))

#print axioms distinct_images
end Closing.Analytic.Polar

/-! The full list Q of 22 quadrics. The output is grouped as twelve
recovery and auxiliary rows, four shape rows, and six additional rows.
The K rows are scaled by ν. The third auxiliary row and the final
additional row are scaled by δ. -/
namespace Closing.Analytic.Polar
variable {L : Type*} [Field L]

/-- Coefficients of α₀+β₀ C+γ₀ D+x(αₓ+βₓ C+γₓ D).
The terms containing y are already stored in the corresponding Row. -/
structure Base (L : Type*) where
  α : L
  β : L
  γ : L
  ax : L
  bx : L
  cx : L

variable (p : Contact L) (g f : Row L) (b c : Base L)

def baseL (h u : L) (z : Lift L) :=
  b.α*h^2 + b.β*(h*z.X+p.δ*u*z.x) + b.γ*(h*z.Y-p.δ*u*z.x) +
  b.ax*h*z.x + b.bx*(z.x*z.X+p.δ*u*z.x) + b.cx*(z.x*z.Y-p.δ*u*z.x)

def baseW (h u : L) (z : Lift L) :=
  b.α*h*u + b.β*h*z.C + b.γ*h*z.D + b.ax*u*z.x + b.bx*z.x*z.C + b.cx*z.x*z.D

def baseK (h u v : L) (z : Lift L) :=
  let I := (h*z.D-z.X*z.C)/p.δ
  let J := (z.Y*z.C-z.X*z.D)/p.δ
  b.α*u^2 + b.β*u*z.C + b.γ*u*z.D + b.ax*Xi u v z + b.bx*I + b.cx*(J-I)

def formL (h : L) (z : Lift L) :=
  g.F z.a z.b - 2*(z.X*g.A z.a z.b+p.δ*z.x*g.A z.l z.n)
    + z.y*(g.α*h+g.β*z.X+g.γ*z.Y)

def fullL₁ (h u : L) (z : Lift L) :=
  (formL p g h z - (h*z.R-p.ν*u*z.y)
    - (z.Y*z.R-p.δ*z.x*z.T-p.ν*z.y*z.D)) + baseL p b h u z

def fullL₂ (h u : L) (z : Lift L) :=
  (formL p f h z + z.R^2 - 2*p.ν*z.y*z.T - p.ν*(u*z.R-h*z.T)) + baseL p c h u z

def formW (h u : L) (z : Lift L) :=
  g.i*z.a*z.l+g.j*z.b*z.n+g.w*(z.a*z.n+z.b*z.l)
    - 2*z.C*g.A z.a z.b - (h+z.Y)*z.T
    + z.y*(g.α*u+g.β*z.C+g.γ*z.D)

def formK (r : Row L) (h u : L) (z : Lift L) :=
  p.ν*(r.F z.l z.n - 2*z.C*r.A z.l z.n)
    + r.α*(u*z.R-h*z.T)
    + r.β*(z.R*z.C-z.X*z.T)
    + r.γ*(z.R*z.D-z.Y*z.T) - r.m * formW g h u z

def fullK₁ (h u v : L) (z : Lift L) :=
  (formK p g g h u z - p.ν*(u+z.D)*z.T) +
   (p.ν*baseK p b h u v z - g.m*baseW b h u z)

def fullK₂ (h u v : L) (z : Lift L) :=
  (formK p g f h u z + p.ν*z.T^2) +
   (p.ν*baseK p c h u v z - f.m*baseW b h u z)

def Fixed (d : Lift L) : Prop :=
  d.x=0 ∧ d.X=0 ∧ d.Y=0 ∧ d.Z=0 ∧ d.C=0 ∧ d.D=0

theorem fixed_pol (h u v : L) (d : Lift L) (hf : Fixed d) :
    let r := fun t => (line p h u v d t).slice
    let D := diff p h u v d
    D (fullL₁ p g b h u) = pol (L₁ p g h u) r ∧
    D (fullL₂ p f c h u) = pol (L₂ p f h u) r ∧
    D (fullK₁ p g b h u v) = pol (νK₁ p g h u) r ∧
    D (fullK₂ p g f b c h u v) = pol (νK₂ p g f h u) r := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := hf
  dsimp only [pol,diff,line,fullL₁,fullL₂,fullK₁,fullK₂,
    formL,formW,formK,baseL,baseK,baseW,L₁,L₂,νK₁,νK₂,rowL,rowK,W,Lift.slice,Xi]
  simp only [e₁,e₂,e₃,e₄,e₅,e₆,mul_zero,add_zero,add_sub_add_right_eq_sub,true_and]

abbrev Result (L : Type*) :=
  (L × L × L × L × L × L × L × L × L × L × L × L) ×
  (L × L × L × L) × (L × L × L × L × L × L)

/-- Apply an arbitrary functional to each of the 22 scalar quadrics.
Evaluation gives Q. Symmetric differencing gives twice Q_U. -/
def output (a₀ a₁ a₂ h u v : L) (D : (Lift L → L) → L) : Result L :=
  ((D (fun z => z.x^2-h*z.x),
    D (fun z => z.y^2-h*z.y),
    D (fun z => h*z.Z-u*z.x-v*(z.X+z.Y)),
    D (fun z => h*z.C-u*z.X-p.δ*Xi u v z),
    D (fun z => h*z.D-u*z.Y+p.δ*Xi u v z),
    D (fun z => h*z.l-u*z.a),
    D (fun z => h*z.n-u*z.b),
    D (fun z => z.X^2 + 2*p.δ*z.x*z.C - p.δ^2*Xi u v z - (h*z.Y-p.δ*u*z.x)),
    D (fun z => z.Y^2 - 2*p.δ*z.x*z.D - p.δ^2*Xi u v z -
        (a₀*h^2+a₁*(h*z.X+p.δ*u*z.x)+a₂*(h*z.Y-p.δ*u*z.x))),
    D (fun z => z.C^2-u*z.D),
    D (fun z => z.D^2-(a₀*u^2+a₁*u*z.C+a₂*u*z.D)),
    D (aux p a₀ a₁ a₂ h u v)),
   (D (fullL₁ p g b h u),D (fullL₂ p f c h u),
    D (fullK₁ p g b h u v),D (fullK₂ p g f b c h u v)),
   (D (fun _ => h^2-u^2-v^2),
    D (fun z => z.x*z.y),
    D (fun z => (z.X+z.Y)*z.l-(z.C+z.D)*z.a),
    D (fun z => (z.X+z.Y)*z.n-(z.C+z.D)*z.b),
    D (fun z => z.a*z.n-z.b*z.l),
    D (fun z => p.δ*z.Z*(z.C-z.D)-2*(h*z.D-z.X*z.C)+(z.Y*z.C-z.X*z.D)-
        p.δ*v*((1-a₂)*z.D-a₁*z.C-a₀*u))))

def derivative (a₀ a₁ a₂ h u v : L) (d : Lift L) :=
  output p g f b c a₀ a₁ a₂ h u v (diff p h u v d)

def restrictSix (y : Result L) :=
  (y.1.1,y.1.2.1,y.2.2.2.1,y.1.2.2.2.2.2.1,
    y.1.2.2.2.1+y.1.2.2.2.2.1,y.2.2.2.2.1)

theorem restrict_formula (a₀ a₁ a₂ : L) (d : Lift L) :
    restrictSix (derivative p g f b c a₀ a₁ a₂ 1 0 1 d) = projection p d := by
  dsimp only [restrictSix,derivative,output,projection,diff]
  simp only [one_mul,zero_mul,sub_zero]

theorem concrete_images {q : Contact L} (a₀ a₁ a₂ : L) (htwo : (2:L) ≠ 0)
    (hp : p.x*p.y=0) (hq : q.x*q.y=0)
    (hx : 2*p.x-1 ≠ 0) (hy : 2*p.y-1 ≠ 0)
    (hne : p.x ≠ q.x ∨ p.y ≠ q.y ∨ p.c+p.d ≠ q.c+q.d) :
    Set.range (derivative p g f b c a₀ a₁ a₂ 1 0 1) ≠
    Set.range (derivative q g f b c a₀ a₁ a₂ 1 0 1) :=
  distinct_images htwo hp hq hx hy hne _ _ restrictSix
    (restrict_formula p g f b c a₀ a₁ a₂)
    (restrict_formula q g f b c a₀ a₁ a₂)

theorem kernel_equiv (a₀ a₁ a₂ h u v : L) (d : Lift L)
    (rec : Recovery p a₀ a₁ a₂ h u v d → Fixed d) :
    derivative p g f b c a₀ a₁ a₂ h u v d = 0 ↔ kernelRows p g f a₀ a₁ a₂ h u v d := by
  have hiff : derivative p g f b c a₀ a₁ a₂ h u v d = 0 ↔
      Recovery p a₀ a₁ a₂ h u v d ∧
      (diff p h u v d (fullL₁ p g b h u) = 0 ∧
       diff p h u v d (fullL₂ p f c h u) = 0 ∧
       diff p h u v d (fullK₁ p g b h u v) = 0 ∧
       diff p h u v d (fullK₂ p g f b c h u v) = 0) ∧
      extraRows p a₀ a₁ a₂ h u v d := by
    simp only [derivative,output,Recovery,extraRows,Prod.mk_eq_zero]
  rw [hiff,kernelRows]
  apply and_congr_right
  intro hr
  obtain ⟨e₁,e₂,e₃,e₄⟩ := fixed_pol p g f b c h u v d (rec hr)
  rw [e₁,e₂,e₃,e₄]
  rfl

#print axioms concrete_images
#print axioms kernel_equiv

variable {K : Type*} [Field K] [Algebra K L]
theorem concrete_kernel_finite (htwo : (2:L) ≠ 0) (a : Generic K p g f) (s : Shape p g f a.τ)
    (a₀ a₁ a₂ u v : L) (d : Lift L)
    (hx : 2*p.x-1 ≠ 0) (hy : 2*p.y-1 ≠ 0)
    (hd : p.d = p.c^2) (hsimple : 4*p.c^3-2*a₂*p.c-a₁ ≠ 0) :
    derivative p g f b c a₀ a₁ a₂ 1 u v d = 0 ↔ ∃ t : L, d = tangent 1 u s.r s.s t := by
  rw [kernel_equiv]
  · exact full_kernel_finite htwo a s a₀ a₁ a₂ u v d hx hy hd hsimple
  intro hr
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉,_,_⟩ := recovery_polarizations p a₀ a₁ a₂ 1 u v d
  unfold Recovery at hr
  dsimp only at hr
  rw [e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉] at hr
  have ht : ∀ x : L, 2*x = 0 ↔ x=0 := fun x => by simp [mul_eq_zero,htwo]
  simp only [ht, one_mul, sub_eq_zero, Xi] at hr
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,_⟩ := hr
  obtain ⟨dx,dy,dX,dY,dZ,dl,dn,da,db⟩ :=
    recover_finite hx hy hd hsimple h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  exact ⟨dx,dX,dY,dZ,dl,dn⟩

theorem concrete_kernel_infinite (htwo : (2:L) ≠ 0) (a : Generic K p g f) (s : Shape p g f a.τ)
    (a₀ a₁ a₂ v : L) (d : Lift L)
    (hx : 1-2*p.x ≠ 0) (hδ : p.δ ≠ 0)
    (hd : p.d = p.c^2) (hsimple : 4*p.c^3-2*a₂*p.c-a₁ ≠ 0) :
    derivative p g f b c a₀ a₁ a₂ 0 1 v d = 0 ↔ ∃ t : L, d = tangent 0 1 s.r s.s t := by
  rw [kernel_equiv]
  · exact full_kernel_infinite htwo a s a₀ a₁ a₂ v d hx hδ hd hsimple
  intro hr
  obtain ⟨_,_,e₃,e₄,e₅,e₆,e₇,_,_,e₁,e₂⟩ := recovery_polarizations p a₀ a₁ a₂ 0 1 v d
  have e₈ := auxiliary_polarization p a₀ a₁ a₂ v d
  unfold Recovery at hr
  dsimp only at hr
  rw [e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈] at hr
  have ht : ∀ x : L, 2*x = 0 ↔ x=0 := fun x => by simp [mul_eq_zero,htwo]
  simp only [ht,one_mul,mul_one,zero_mul,sub_eq_zero,Xi] at hr
  obtain ⟨_,_,h₃,h₄,h₅,h₆,h₇,_,_,h₁,h₂,h₈⟩ := hr
  let Z := p.x+v*(p.c+p.d)
  let E := 2*Z*d.Z-(d.Z-v*(d.C+d.D))+2*(p.c+p.d)*(d.C+d.D)
  have eE : 2*(E/2) = E := mul_div_cancel₀ _ htwo
  have hZ : 2*Z*d.Z = d.Z-v*(d.C+d.D)+2*(E/2)-2*(p.c+p.d)*(d.C+d.D) := by
    rw [eE]
    unfold E
    ring
  obtain ⟨dl,dn,dx,dX,dY,dZ,da,db⟩ := recover_infinite hx hδ hd hsimple h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rfl rfl (by rw [mul_comm 2 p.δ,mul_assoc,eE]; rw [mul_comm 2 p.δ] at h₈; exact h₈) hZ
  exact ⟨dx,dX,dY,dZ,dl,dn⟩


theorem concrete_all_tangents {τ : L} (s : Shape p g f τ)
    (a₀ a₁ a₂ h u v t : L) :
    derivative p g f b c a₀ a₁ a₂ h u v (tangent h u s.r s.s t) = 0 := by
  rw [kernel_equiv]
  · exact tangent_in_kernel s a₀ a₁ a₂ h u v t
  · intro _
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms concrete_kernel_finite
#print axioms concrete_kernel_infinite
#print axioms concrete_all_tangents
end Closing.Analytic.Polar
