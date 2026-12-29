module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-!
Section 10.4. Linear compatibility of the three groups of specialized
coefficient pairs. All scalars are complex, and cubics are reduced mod C⁴−1.
-/
namespace C2.Compatibility

structure Poly where
  c0 : ℂ
  c1 : ℂ
  c2 : ℂ
  c3 : ℂ

namespace Poly

instance : Add Poly where add a b := ⟨a.c0+b.c0, a.c1+b.c1, a.c2+b.c2, a.c3+b.c3⟩
instance : Neg Poly where neg a := ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩
instance : Sub Poly where sub a b := ⟨a.c0-b.c0, a.c1-b.c1, a.c2-b.c2, a.c3-b.c3⟩
instance : SMul ℂ Poly where smul k a := ⟨k*a.c0,k*a.c1,k*a.c2,k*a.c3⟩
theorem plus (a b : Poly) : a+b=⟨a.c0+b.c0,a.c1+b.c1,a.c2+b.c2,a.c3+b.c3⟩ := rfl
theorem neg (a : Poly) : -a=⟨-a.c0,-a.c1,-a.c2,-a.c3⟩ := rfl
theorem sub (a b : Poly) : a-b=⟨a.c0-b.c0,a.c1-b.c1,a.c2-b.c2,a.c3-b.c3⟩ := rfl
theorem scale (k : ℂ) (a : Poly) : k • a=⟨k*a.c0,k*a.c1,k*a.c2,k*a.c3⟩ := rfl
def C (a : Poly) : Poly := ⟨a.c3,a.c0,a.c1,a.c2⟩
def D (a : Poly) : Poly := ⟨a.c2,a.c3,a.c0,a.c1⟩
def M (a : Poly) := C a + D a
def N (a : Poly) := D a - C a
def R (a : Poly) := a + D a
def S (a : Poly) := a - D a
def const (c : ℂ) : Poly := ⟨c,0,0,0⟩
def L : Poly := ⟨2,1,-1,0⟩
def m : Poly := ⟨0,1,1,0⟩
def n : Poly := ⟨0,-1,1,0⟩
def m2 : Poly := ⟨2,1,3,4⟩  -- M(1+2M)
def single (a b : ℂ) : Poly := ⟨a,b,0,0⟩
def even (a b : ℂ) : Poly := ⟨a,0,b,0⟩
end Poly

open Poly
structure Row where
  h : Poly
  u : Poly

/-- The two triples are affine in k=(2,1,0), the cubic coefficients
vanish, and the x- and y-couplings of (10.4) hold. -/
def rule (a b c : Row) (j : ℂ) : Prop :=
  a.h.c3 = 0 ∧ b.h.c3 = 0 ∧ c.h.c3 = 0 ∧
  a.u.c3 = 0 ∧ b.u.c3 = 0 ∧ c.u.c3 = 0 ∧
  2*b.h.c2 = a.h.c2 + c.h.c2 ∧
  2*b.u.c2 = a.u.c2 + c.u.c2 ∧
  b.u.c0 - a.u.c0 + (a.u.c2 - b.u.c2) =
    c.h.c2 - (a.h.c1 - b.h.c1 + c.h.c1) + j ∧
  c.u.c0 - a.u.c0 + 2*(a.u.c2 - b.u.c2) = a.h.c2 - b.h.c2

def first1 (y : ℂ) (η : Poly) : Row :=
  ⟨(2*y-1) • η, const 0⟩

def first2 (x y : ℂ) (ξ η z : Poly) : Row :=
  ⟨z + x • η + y • ξ,-ξ⟩

def first3 (p u s t x : ℂ) (ξ z : Poly) : Row :=
  let Y := p • m + u • L
  let n' := s • m + t • L
  ⟨(2:ℂ) • D (Y+z) - (2*x) • n', (2*x) • Y + (2*x-1) • z - (2:ℂ) • D ξ⟩

def first4 (p u s t x : ℂ) (ξ z : Poly) : Row :=
  ⟨-N z + (2*t*x) • L - (2*p) • m2, N ξ - (2*u*x) • L + (1-2*x) • z + (2*s) • m2⟩

set_option maxHeartbeats 4000000 in
theorem first (p u s t : ℂ) (ξ₀ ξ₁ ξ₂ η₀ η₁ η₂ z₀ z₁ z₂ : Poly)
    (hx : ξ₀.c0 = 0) (hy : η₀.c0 = 0) (hz : z₀.c0 = 0)
    (a : rule (first1 0 η₀) (first1 0 η₁) (first1 1 η₂) 0)
    (b : rule (first2 0 0 ξ₀ η₀ z₀) (first2 1 0 ξ₁ η₁ z₁) (first2 0 1 ξ₂ η₂ z₂) (-2*p))
    (c : rule (first3 p u s t 0 ξ₀ z₀) (first3 p u s t 1 ξ₁ z₁) (first3 p u s t 0 ξ₂ z₂) (2*s))
    (d : rule (first4 p u s t 0 ξ₀ z₀) (first4 p u s t 1 ξ₁ z₁) (first4 p u s t 0 ξ₂ z₂) (-p-5*u-2*s)) :
    p = 0 ∧ u = 0 ∧ s = 0 ∧ t = 0 ∧
    ξ₀ = const 0 ∧ ξ₁ = const 0 ∧ ξ₂ = const 0 ∧
    z₀ = const 0 ∧ z₁ = const 0 ∧ z₂ = const 0 ∧
    η₀ = single 0 η₀.c1 ∧ η₁ = const η₁.c0 ∧ η₂ = single η₂.c0 η₀.c1 := by

  simp only [rule, first1, first2, first3, first4, m, L, m2, D, N, C, const,
    plus, sub, scale, neg,
    mul_zero, zero_mul, one_mul, mul_one, neg_zero, zero_sub, sub_zero, add_zero, zero_add, mul_neg_one, neg_one_mul] at a b c d
  have h3 : ξ₀.c3 = 0 ∧ ξ₁.c3 = 0 ∧ ξ₂.c3 = 0 ∧
      z₀.c3 = 0 ∧ z₁.c3 = 0 ∧ z₂.c3 = 0 ∧
      η₀.c3 = 0 ∧ η₁.c3 = 0 ∧ η₂.c3 = 0 := by grind
  obtain ⟨u0,u1,u2,v0,v1,v2,w0,w1,w2⟩ := h3
  simp only [u0,u1,u2,v0,v1,v2,w0,w1,w2,hx,hz,add_zero,sub_zero,zero_sub,mul_zero,neg_zero] at a b c d
  have h1 : z₀.c1 = -p-u ∧ z₁.c1 = -p-u ∧ z₂.c1 = -p-u ∧
      ξ₀.c1 = 0 ∧ ξ₁.c1 = 0 ∧ ξ₂.c1 = 0 := by grind
  obtain ⟨r0,r1,r2,k0,k1,k2⟩ := h1
  simp only [r0,r1,r2,k0,k1,k2,zero_add,add_zero,sub_zero,zero_sub,mul_zero,neg_zero] at a b c d
  have h2 : z₀.c2 = 7*p-u ∧ z₁.c2 = 7*p-u ∧ z₂.c2 = 7*p-u ∧
      ξ₀.c2 = 8*s ∧ ξ₁.c2 = 8*s ∧ ξ₂.c2 = 8*s := by grind
  obtain ⟨f0,f1,f2,g0,g1,g2⟩ := h2
  simp only [f0,f1,f2,g0,g1,g2] at a b c d
  have eq : s+t=0 ∧ u=3*p := by grind
  have eq1 : t = -s := by grind
  simp only [eq.2,eq1] at a b c d
  have e2 : η₀.c2 = 4*s ∧ η₁.c2 = 4*s ∧ η₂.c2 = -4*s := by grind
  simp only [e2.1,e2.2.1,e2.2.2] at a b
  have gx : ξ₂.c0 = 4*s := by grind
  have gy : ξ₂.c0 = 0 := by grind
  have st : s=0 ∧ t=0 := by grind
  simp only [st.1,gy,mul_zero,add_zero,sub_zero,zero_add,neg_zero,zero_sub] at a b c d
  have eqx : ξ₁.c0 = 2*p := by grind
  simp only [eqx] at b c d
  have eqz : z₁.c0 = 0 ∧ z₂.c0 = 0 := by grind
  simp only [eqz.1,eqz.2] at d
  have eqp : p=0 := by clear * - d; grind
  have eq2 : u=0 := by rw [eq.2,eqp,mul_zero]
  cases ξ₀; cases ξ₁; cases ξ₂; cases η₀; cases η₁; cases η₂; cases z₀; cases z₁; cases z₂
  simp only [Poly.mk.injEq, single, const] at *
  grind (branches := 64)

#print axioms first

theorem reducedMiddle (A B E F F₀ : ℂ) (h₁ : 2*(A-B) = F) (h₂ : A-B = 2*F₀+F)
    (h₃ : 4*B-2*A = E-F) (h₄ : 2*B-A = -F₀-E) :
    A = 3*B ∧ E = 2*B ∧ F = 4*B ∧ F₀ = -B := by
  grind

/-- Middle pair of rows, once for each component. We choose the
remaining constant translations so the type with k = 0 is centered. -/
def midA (B B₀ k : ℂ) : Poly := ⟨3*B*k,-(B*k+B₀),B*k+B₀,0⟩
def midB (B k : ℂ) : Poly := ⟨2*B*k,-(4*k-1)*B,(4*k-1)*B,0⟩

set_option maxHeartbeats 2000000 in
theorem middle (a₀ a₁ a₂ b₀ b₁ b₂ : Poly)
    (ha : a₂.c0 = 0) (hb : b₂.c0 = 0)
    (r : rule ⟨b₀,-a₀⟩ ⟨b₁,-a₁⟩ ⟨b₂,-a₂⟩ 0)
    (s : rule ⟨M b₀,-M a₀⟩ ⟨M b₁,-M a₁⟩ ⟨M b₂,-M a₂⟩ 0) :
    ∃ B B₀ : ℂ, a₀ = midA B B₀ 2 ∧ a₁ = midA B B₀ 1 ∧ a₂ = midA B B₀ 0 ∧
      b₀ = midB B 2 ∧ b₁ = midB B 1 ∧ b₂ = midB B 0 := by
  refine ⟨a₁.c2-a₂.c2, a₂.c2, ?_⟩
  simp only [rule, M, C, D, plus, neg, ha, hb, neg_zero, zero_add, add_zero] at r s
  have h : a₀.c3 = 0 ∧ a₁.c3 = 0 ∧ a₂.c3 = 0 ∧ b₀.c3 = 0 ∧ b₁.c3 = 0 ∧ b₂.c3 = 0 := by grind
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  simp only [h0,h1,h2,h3,h4,h5,zero_add,add_zero,neg_zero] at r s
  have h' : a₀.c1 = -a₀.c2 ∧ a₁.c1 = -a₁.c2 ∧ a₂.c1 = -a₂.c2 ∧
      b₀.c1 = -b₀.c2 ∧ b₁.c1 = -b₁.c2 ∧ b₂.c1 = -b₂.c2 := by grind
  obtain ⟨g0,g1,g2,g3,g4,g5⟩ := h'
  simp only [g0,g1,g2,g3,g4,g5] at r s
  have q : a₀.c2 = 2*a₁.c2-a₂.c2 ∧ b₀.c2 = 2*b₁.c2-b₂.c2 ∧
      a₀.c0 = 2*a₁.c0 ∧ b₀.c0 = 2*b₁.c0 := by grind
  obtain ⟨q0,q1,q2,q3⟩ := q
  simp only [q0,q1,q2,q3] at r s
  have hm := reducedMiddle a₁.c0 (a₁.c2-a₂.c2) b₁.c0 (b₁.c2-b₂.c2) b₂.c2
    (by clear * - r; grind) (by clear * - r; grind)
    (by clear * - s; grind) (by clear * - s; grind)
  have q' : a₁.c0 = 3*(a₁.c2-a₂.c2) ∧ b₁.c0 = 2*(a₁.c2-a₂.c2) ∧
      b₁.c2 = 3*(a₁.c2-a₂.c2) ∧ b₂.c2 = -(a₁.c2-a₂.c2) := by clear * - hm; grind
  cases a₀; cases a₁; cases a₂; cases b₀; cases b₁; cases b₂
  simp only [midA,midB,Poly.mk.injEq] at *
  grind (branches := 64)

#print axioms middle

/-- The K₁ cubic terms at d = 0 and d = 2. -/
theorem killMiddle (B₁ B₂ : ℂ)
    (ho : ((4 : ℂ) • C (midB B₁ 2)).c3 = 0)
    (hy : ((4 : ℂ) • C (midB B₂ 0)).c3 = 0) : B₁ = 0 ∧ B₂ = 0 := by
  simp only [scale, C, midB] at ho hy
  grind

def L₁ (x y o : ℂ) (a b η r t : Poly) : Row :=
  ⟨(-2:ℂ) • C (y • a + o • b) - R (r + (4:ℂ) • η) + x • t,
   (2*x) • (a+b) + R η - (4*x) • η - x • r⟩

def L₂ (x y k : ℂ) (a η r t : Poly) : Row :=
  ⟨(8*y) • C a + (8:ℂ) • η + (12:ℂ) • D η + (2*k) • R r + (1-2*y) • t,
   (-8*x) • a + (12*x) • η - (2*k) • R η + (2*y-1) • r⟩

def K₁ (y o : ℂ) (a b η r t : Poly) : Row :=
  ⟨const 0, -R (t + (4:ℂ) • r + (16:ℂ) • η) -
    (4:ℂ) • C ((1+y) • a + (1+o) • b)⟩

def K₂plus (k : ℂ) (r t : Poly) : Row :=
  ⟨(4:ℂ) • t, (2*k-3) • R t - (4:ℂ) • r⟩

set_option maxHeartbeats 4000000 in
theorem last (p q v B₁ B₂ : ℂ) (r₀ r₁ r₂ t₀ t₁ t₂ : Poly)
    (hr : r₀.c0 = 0) (ht : t₀.c0 = 0)
    (a : rule (L₁ 0 0 1 (B₁ • n) (B₂ • n) (single 0 v) r₀ t₀)
              (L₁ 1 0 0 (B₁ • n) (B₂ • n) (const p) r₁ t₁)
              (L₁ 0 1 0 (B₁ • n) (B₂ • n) (single q v) r₂ t₂) 0)
    (b : rule (L₂ 0 0 2 (B₁ • n) (single 0 v) r₀ t₀)
              (L₂ 1 0 1 (B₁ • n) (const p) r₁ t₁)
              (L₂ 0 1 0 (B₁ • n) (single q v) r₂ t₂) 0)
    (c : rule (K₁ 0 1 (B₁ • n) (B₂ • n) (single 0 v) r₀ t₀)
              (K₁ 0 0 (B₁ • n) (B₂ • n) (const p) r₁ t₁)
              (K₁ 1 0 (B₁ • n) (B₂ • n) (single q v) r₂ t₂) 0)
    (d : rule (K₂plus 2 r₀ t₀) (K₂plus 1 r₁ t₁) (K₂plus 0 r₂ t₂) 0) :
    p = 0 ∧ q = 0 ∧ v = 0 ∧ B₁ = 0 ∧ B₂ = 0 ∧
    r₀ = const 0 ∧ r₁ = const 0 ∧ r₂ = const 0 ∧ t₀ = const 0 ∧ t₁ = const 0 ∧ t₂ = const 0 := by
  simp only [rule, L₁, L₂, K₁, K₂plus, n, R, C, D, single, const, hr, ht,
    plus, sub, neg, scale, mul_zero, zero_mul, one_mul, mul_one, zero_sub, sub_zero,
    add_zero, zero_add, mul_neg_one, neg_one_mul] at a b c d
  have h3 : t₀.c3 = 0 ∧ t₁.c3 = 0 ∧ t₂.c3 = 0 := by clear * - d; grind
  obtain ⟨h0,h1,h2⟩ := h3
  simp only [h0,h1,h2,zero_add,add_zero,mul_zero] at a b c d
  have hv : v=0 ∧ r₁.c3=0 := by clear * - a; grind
  simp only [hv.1,hv.2,zero_add,add_zero,sub_zero,mul_zero] at a b c d
  have h3 : r₀.c3=0 ∧ r₂.c3=0 := by clear * - b; grind
  simp only [h3.1,h3.2,zero_add,add_zero,sub_zero,mul_zero] at a b c d
  have h1t : t₀.c1=0 ∧ t₁.c1=0 ∧ t₂.c1=0 := by clear * - d; grind
  have h1r : B₁=0 ∧ B₂=0 ∧ r₀.c1=0 ∧ r₁.c1=0 ∧ r₂.c1=0  := by
    have aa := a.1
    have ab := a.2.1
    have ac := a.2.2.1
    have ba := b.1
    have bc := b.2.2.1
    clear * - aa ab ac ba bc
    have hb : B₁ = 0 := by clear * - bc; grind
    have h0 : r₀.c1 = 0 := by clear * - ba; grind
    simp only [hb,h0,mul_zero,sub_zero] at aa ac
    grind
  obtain ⟨g0,g1,g2⟩ := h1t
  obtain ⟨u0,u1,k0,k1,k2⟩ := h1r
  simp only [g0,g1,g2,u0,u1,k0,k1,k2,zero_add,add_zero,sub_zero,zero_sub,neg_zero,mul_zero] at a b c d
  have e1 : q = 2*(p-r₁.c2) ∧ r₁.c0+r₁.c2 = r₀.c2-4*p+t₁.c2 ∧
      r₂.c0+r₂.c2 = r₀.c2-4*q ∧ t₁.c2 = 2*r₁.c2 := by clear * - a; grind
  have eB : r₁.c0 = r₀.c2-4*p+r₁.c2 := by linear_combination e1.2.1 + e1.2.2.2
  simp only [eB,e1.1,e1.2.2.2] at b d
  have e2 : r₂.c2 = r₀.c2-4*p-2*r₁.c2 ∧ t₀.c2 = -8*p+20*r₁.c2 ∧ t₂.c2 = 8*p-16*r₁.c2 := by
    have bh := b.2.2.2.2.2.2.1
    have bu := b.2.2.2.2.2.2.2.1
    have dh := d.2.2.2.2.2.2.1
    clear * - bh bu dh
    constructor
    · clear * - bu; grind
    · constructor
      · linear_combination -bh/2 - dh/8
      · linear_combination bh/2 - dh/8
  have eC : r₂.c0 = r₀.c2-4*q-r₂.c2 := by clear * - e1; grind
  simp only [eC,e1.1,e2.1,e2.2.1,e2.2.2] at b d
  have e3 : 2*r₀.c2 = 6*p-r₁.c2 ∧ 2*r₀.c2 = 8*r₁.c2 := by
    have bx := b.2.2.2.2.2.2.2.2.1
    have byy := b.2.2.2.2.2.2.2.2.2
    exact ⟨by clear * - byy; grind, by clear * - bx; grind⟩
  have e4 : 2*r₀.c2 = 16*r₁.c2-4*p := by
    have dx := d.2.2.2.2.2.2.2.2.1
    clear * - dx; grind
  have finish : p = 0 ∧ r₀.c2 = 0 ∧ r₁.c2 = 0 := by
    clear * - e3 e4
    have q1 : r₀.c2 = 0 := by grind
    simp only [q1,mul_zero] at e3 e4
    have q2 : r₁.c2 = 0 := by grind
    simp only [q2,mul_zero,sub_zero] at e3
    exact ⟨by clear * - e3; grind,q1,q2⟩
  simp only [finish.1,finish.2.1,finish.2.2,mul_zero,zero_sub,sub_zero,add_zero,zero_add] at e1 e2 eB
  have rc : r₂.c0 = 0 := by simp only [eC,e1.1,e2.1,finish.2.1,mul_zero,sub_zero]
  have t1t2 : t₁.c0 = 0 ∧ t₂.c0 = 0 := by
    have cu := c.2.2.2.2.2.2.2.1
    have du := d.2.2.2.2.2.2.2.1
    simp only [e1.1,e1.2.2.2,e2.1,e2.2.1,e2.2.2,eB,rc,finish.1,finish.2.1,finish.2.2,
      mul_zero,neg_zero,zero_add,add_zero,sub_zero] at cu du
    constructor
    · linear_combination -3*cu/4 + du/4
    · linear_combination -cu/2 + du/2
  clear a b c d e3 e4
  cases r₀; cases r₁; cases r₂; cases t₀; cases t₁; cases t₂
  simp only [Poly.mk.injEq, const] at *
  grind (branches := 64)

#print axioms killMiddle
#print axioms last

namespace Poly
/-- Evaluation at one of the four roots. -/
def ev (p : Poly) (z : ℂ) := p.c0 + p.c1*z + p.c2*z^2 + p.c3*z^3

theorem ev_C (p : Poly) (z : ℂ) (hz : z^4 = 1) : (C p).ev z = z * p.ev z := by
  simp only [ev,C]
  linear_combination -p.c3*hz

theorem ev_D (p : Poly) (z : ℂ) (hz : z^4 = 1) : (D p).ev z = z^2 * p.ev z := by
  change (C (C p)).ev z = _
  rw [ev_C _ _ hz, ev_C _ _ hz]
  ring

theorem ev_add (p q : Poly) (z : ℂ) : (p+q).ev z = p.ev z + q.ev z := by
  simp only [ev, plus]; ring
theorem ev_sub (p q : Poly) (z : ℂ) : (p-q).ev z = p.ev z - q.ev z := by
  simp only [ev, sub]; ring
theorem ev_scale (p : Poly) (k z : ℂ) : (k • p).ev z = k*p.ev z := by
  simp only [ev, scale]; ring
theorem ev_m2 (z : ℂ) (hz : z^4 = 1) :
    m2.ev z = (z+z^2)*(1+2*(z+z^2)) := by
  simp only [ev,m2]
  linear_combination -2*hz

open Complex in
theorem determines (p q : Poly) (h : ∀ z : ℂ, z^4=1 → p.ev z = q.ev z) : p = q := by
  have hp := h 1 (by ring)
  have hn := h (-1) (by ring)
  have hi := h I (by rw [show 4=2*2 from rfl,pow_mul,I_sq]; ring)
  have hj := h (-I) (by rw [show 4=2*2 from rfl,pow_mul,neg_sq,I_sq]; ring)
  have i3 : I^3 = -I := by rw [pow_succ,I_sq,neg_one_mul]
  simp only [ev, neg_sq, I_sq, i3, show (-I)^3 = I by rw [pow_succ,neg_sq,I_sq]; ring] at hp hn hi hj
  have h0 : p.c0 = q.c0 := by linear_combination (hp + hn + hi + hj)/4
  have h2 : p.c2 = q.c2 := by linear_combination (hp + hn - hi - hj)/4
  have h13 : p.c1+p.c3 = q.c1+q.c3 := by linear_combination (hp-hn)/2
  have h13' : (p.c1-p.c3)*I = (q.c1-q.c3)*I := by linear_combination (hi-hj)/2
  have hs := mul_right_cancel₀ I_ne_zero h13'
  have h1 : p.c1 = q.c1 := by linear_combination (h13 + hs)/2
  have h3 : p.c3 = q.c3 := by linear_combination (h13 - hs)/2
  cases p; cases q; simp only [Poly.mk.injEq] at *
  exact ⟨h0,h1,h2,h3⟩

theorem affine_unique (X Y U V : Poly)
    (h : X+Y = U+V) (k : M (X-Y) - Y = M (U-V) - V) : X=U ∧ Y=V := by
  have hh : Y + (2:ℂ) • M Y = V + (2:ℂ) • M V := by
    simp only [M,C,D,plus,sub,scale,Poly.mk.injEq] at *
    obtain ⟨h0,h1,h2,h3⟩ := h
    obtain ⟨k0,k1,k2,k3⟩ := k
    exact ⟨by linear_combination h3 + h2 - k0, by linear_combination h0 + h3 - k1,
      by linear_combination h1 + h0 - k2, by linear_combination h2 + h1 - k3⟩
  have hy : Y=V := by
    cases Y; cases V
    simp only [M,C,D,plus,scale,Poly.mk.injEq] at hh ⊢
    obtain ⟨h0,h1,h2,h3⟩ := hh
    exact ⟨by linear_combination (h0 - 2*h3 + 2*h2)/5, by linear_combination (h1 - 2*h0 + 2*h3)/5,
      by linear_combination (h2 - 2*h1 + 2*h0)/5, by linear_combination (h3 - 2*h2 + 2*h1)/5⟩
  rw [hy] at h
  refine ⟨?_,hy⟩
  cases X; cases U
  simp only [plus,Poly.mk.injEq,add_left_inj] at h ⊢
  exact h

/-- Normalize either pair, (X',Y') or (l,n), by its common translation
at M=0. The remaining two coefficients are common to all three types. -/
theorem affine_pair (X Y : Poly) (a b c d : ℂ)
    (h : X + Y = const a + b • m)
    (k : M (X - Y) - Y = const c + d • m) :
    let p := b/2
    let u := (a+2*c-d-p)/5
    X = const (a+c) + p • m - u • L ∧ Y = const (-c) + p • m + u • L := by
  apply affine_unique
  · rw [h]
    simp only [plus,sub,scale,const,m,L,Poly.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · rw [k]
    simp only [M,C,D,plus,sub,scale,const,m,L,Poly.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩

end Poly

structure JRow where
  h : ℂ
  u : ℂ
  v : ℂ
  x : ℂ
  y : ℂ
  X : ℂ
  Y : ℂ
  A : ℂ
  B : ℂ
  R : ℂ
  Z : ℂ
  TC : ℂ
  TD : ℂ
  TA : ℂ
  TB : ℂ
  TP : ℂ

def observed (j : JRow) (x y o k : ℂ) : Row :=
  ⟨⟨j.h+j.x*x+j.y*y+j.R*k, j.X+j.A*(1-y)+j.B*(1-o), j.Y+j.R*k, 0⟩,
   ⟨j.u+(j.Y-j.X+j.Z)*x+j.R*y+j.TP*k,
      j.TC+j.TA*(1-y)+j.TB*(1-o), j.TD+j.TP*k, 0⟩⟩

theorem criterion (j : JRow) :
    rule (observed j 0 0 1 2) (observed j 1 0 0 1) (observed j 0 1 0 0) j.Z := by
  simp only [rule, observed]
  grind

theorem recover (j : JRow)
    (h0 : observed j 0 0 1 2 = ⟨const 0,const 0⟩)
    (h1 : observed j 1 0 0 1 = ⟨const 0,const 0⟩)
    (h2 : observed j 0 1 0 0 = ⟨const 0,const 0⟩)
    (hv : j.v = 0) (hz : j.Z = 0) :
    j = ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  cases j
  simp only [observed, const, Row.mk.injEq, Poly.mk.injEq, JRow.mk.injEq, mul_zero,
    mul_one, add_zero, sub_zero, sub_self] at *
  grind (branches := 40)

#print axioms Poly.determines
#print axioms Poly.affine_pair
#print axioms criterion
#print axioms recover

/-- A triple of cubics in the order d=0,1,2. -/
structure Three where
  o : Poly
  x : Poly
  y : Poly

def zeroThree : Three := ⟨const 0, const 0, const 0⟩

theorem Three.isZero (w : Three) (ho : w.o = const 0) (hx : w.x = const 0)
    (hy : w.y = const 0) : w = zeroThree := by
  cases w; exact (Three.mk.injEq ..).mpr ⟨ho,hx,hy⟩

/-- The normalized variables. X',Y',l,n are represented by p,u,s,t
through the affine-pair lemma. -/
structure Vars where
  p : ℂ
  u : ℂ
  s : ℂ
  t : ℂ
  ξ : Three
  η : Three
  z : Three
  a : Three
  b : Three
  c : Three
  d : Three
  r : Three
  w : Three

def zeroVars : Vars := ⟨0,0,0,0,zeroThree,zeroThree,zeroThree,zeroThree,zeroThree,
    zeroThree,zeroThree,zeroThree,zeroThree⟩

/-- A specialized row is realized by a linear functional at all twelve
contacts. The v-coordinate has the stated slope in M. -/
def represented (a b c : Row) (slope : ℂ) : Prop :=
  ∃ j : JRow, observed j 0 0 1 2 = a ∧ observed j 1 0 0 1 = b ∧
    observed j 0 1 0 0 = c ∧ j.Z = slope

theorem represented.rule_of {a b c : Row} {slope : ℂ} (h : represented a b c slope) :
    rule a b c slope := by
  obtain ⟨j,rfl,rfl,rfl,rfl⟩ := h
  exact criterion j

def middleRows (a b : Three) : Prop :=
  represented ⟨b.o,-a.o⟩ ⟨b.x,-a.x⟩ ⟨b.y,-a.y⟩ 0 ∧
  represented ⟨M b.o,-M a.o⟩ ⟨M b.x,-M a.x⟩ ⟨M b.y,-M a.y⟩ 0

/-- The row equations at the stages in which they are used. Here a,c
denote the two hA variations and b,d denote the two T_A variations.
The last four pairs are those obtained after the K₁ cubic comparison. -/
structure Staged (v : Vars) : Prop where
  centered : v.ξ.o.c0=0 ∧ v.η.o.c0=0 ∧ v.z.o.c0=0 ∧ v.a.y.c0=0 ∧ v.b.y.c0=0 ∧
    v.c.y.c0=0 ∧ v.d.y.c0=0 ∧ v.r.o.c0=0 ∧ v.w.o.c0=0
  firstOne : represented (first1 0 v.η.o) (first1 0 v.η.x) (first1 1 v.η.y) 0
  firstTwo : represented (first2 0 0 v.ξ.o v.η.o v.z.o)
    (first2 1 0 v.ξ.x v.η.x v.z.x) (first2 0 1 v.ξ.y v.η.y v.z.y) (-2*v.p)
  firstThree : represented (first3 v.p v.u v.s v.t 0 v.ξ.o v.z.o)
    (first3 v.p v.u v.s v.t 1 v.ξ.x v.z.x) (first3 v.p v.u v.s v.t 0 v.ξ.y v.z.y) (2*v.s)
  firstFour : represented (first4 v.p v.u v.s v.t 0 v.ξ.o v.z.o)
    (first4 v.p v.u v.s v.t 1 v.ξ.x v.z.x) (first4 v.p v.u v.s v.t 0 v.ξ.y v.z.y)
    (-v.p-5*v.u-2*v.s)
  midOne : middleRows v.a v.b
  midTwo : middleRows v.c v.d
  cubicO : ((4:ℂ) • C v.b.o).c3 = 0
  cubicY : ((4:ℂ) • C v.d.y).c3 = 0
  lastOne : represented (L₁ 0 0 1 v.a.o v.c.o v.η.o v.r.o v.w.o)
    (L₁ 1 0 0 v.a.x v.c.x v.η.x v.r.x v.w.x) (L₁ 0 1 0 v.a.y v.c.y v.η.y v.r.y v.w.y) 0
  lastTwo : represented (L₂ 0 0 2 v.a.o v.η.o v.r.o v.w.o)
    (L₂ 1 0 1 v.a.x v.η.x v.r.x v.w.x) (L₂ 0 1 0 v.a.y v.η.y v.r.y v.w.y) 0
  lastThree : represented (K₁ 0 1 v.a.o v.c.o v.η.o v.r.o v.w.o)
    (K₁ 0 0 v.a.x v.c.x v.η.x v.r.x v.w.x) (K₁ 1 0 v.a.y v.c.y v.η.y v.r.y v.w.y) 0
  lastFour : represented (K₂plus 2 v.r.o v.w.o) (K₂plus 1 v.r.x v.w.x) (K₂plus 0 v.r.y v.w.y) 0

theorem midA_zero (B k : ℂ) : midA 0 B k = B • n := by
  simp [midA,scale,n]
theorem midB_zero (k : ℂ) : midB 0 k = const 0 := by simp [midB,const]

set_option maxHeartbeats 2000000 in
theorem all_zero (v : Vars) (h : Staged v) : v = zeroVars := by
  obtain ⟨hx,hy,hz,ha,hb,hc,hd,hr,hw⟩ := h.centered
  obtain ⟨hp,hu,hs,ht,xo,xx,xy,zo,zx,zy,eo,ex,ey⟩ :=
    first v.p v.u v.s v.t v.ξ.o v.ξ.x v.ξ.y v.η.o v.η.x v.η.y v.z.o v.z.x v.z.y
      hx hy hz h.firstOne.rule_of h.firstTwo.rule_of h.firstThree.rule_of h.firstFour.rule_of
  obtain ⟨B,A,ao,ax,ay,bo,bx,byy⟩ :=
    middle _ _ _ _ _ _ ha hb h.midOne.1.rule_of h.midOne.2.rule_of
  obtain ⟨D,E,co,cx,cy,do',dx,dy⟩ :=
    middle _ _ _ _ _ _ hc hd h.midTwo.1.rule_of h.midTwo.2.rule_of
  obtain ⟨rfl,rfl⟩ := killMiddle B D (by rw [← bo]; exact h.cubicO) (by rw [← dy]; exact h.cubicY)
  simp only [midA_zero,midB_zero] at ao ax ay bo bx byy co cx cy do' dx dy
  have h1 := h.lastOne.rule_of
  have h2 := h.lastTwo.rule_of
  have h3 := h.lastThree.rule_of
  rw [eo,ex,ey,ao,ax,ay,co,cx,cy] at h1 h3
  rw [eo,ex,ey,ao,ax,ay] at h2
  obtain ⟨eqp,eqq,eqv,rfl,rfl,ro,rx,ry,wo,wx,wy⟩ :=
    last v.η.x.c0 v.η.y.c0 v.η.o.c1 A E _ _ _ _ _ _ hr hw h1 h2 h3 h.lastFour.rule_of
  have kn : (0:ℂ) • n = const 0 := by simp [scale,const]
  simp only [kn] at ao ax ay co cx cy
  rw [eqv] at eo
  rw [eqp] at ex
  rw [eqq,eqv] at ey
  have hx0 := Three.isZero v.ξ xo xx xy
  have hy0 := Three.isZero v.η eo ex ey
  have hz0 := Three.isZero v.z zo zx zy
  have ha0 := Three.isZero v.a ao ax ay
  have hb0 := Three.isZero v.b bo bx byy
  have hc0 := Three.isZero v.c co cx cy
  have hd0 := Three.isZero v.d do' dx dy
  have hr0 := Three.isZero v.r ro rx ry
  have hw0 := Three.isZero v.w wo wx wy
  cases v
  exact (Vars.mk.injEq ..).mpr ⟨hp,hu,hs,ht,hx0,hy0,hz0,ha0,hb0,hc0,hd0,hr0,hw0⟩

#print axioms all_zero

namespace Special
inductive Slot
  | h | u | v | x | y | X | Y | A | B | R | Z | TC | TD | TA | TB | TP
  deriving DecidableEq
inductive Label
  | o | x | y

def Lab (l : Label) : ℂ × ℂ × ℂ × ℂ :=
  match l with
  | .o => (0,0,1,2)
  | .x => (1,0,0,1)
  | .y => (0,1,0,0)

def sel (t : Three) : Label → Poly
  | .o => t.o
  | .x => t.x
  | .y => t.y

abbrev Vec := Slot → ℂ

def liftAt (x y o k z h u v : ℂ) : Vec
  | .h => h
  | .u => u
  | .v => v
  | .x => h*x
  | .y => h*y
  | .X => h*z-u*x
  | .Y => h*z^2+u*x
  | .A => h*z*(1-y)
  | .B => h*z*(1-o)
  | .R => h*k*(1+z^2)+u*y
  | .Z => u*x+v*(z+z^2)
  | .TC => u*z
  | .TD => u*z^2
  | .TA => u*z*(1-y)
  | .TB => u*z*(1-o)
  | .TP => u*k*(1+z^2)

def lift (l : Label) (z h u v : ℂ) : Vec :=
  let (x,y,o,k) := Lab l
  liftAt x y o k z h u v

def tangent (w : Vars) (l : Label) (z : ℂ) : Vec
  | .h | .u | .v => 0
  | .x => (sel w.ξ l).ev z
  | .y => (sel w.η l).ev z
  | .X => w.p*(z+z^2)-w.u*(2+z-z^2)-(sel w.z l).ev z
  | .Y => w.p*(z+z^2)+w.u*(2+z-z^2)+(sel w.z l).ev z
  | .A => (sel w.a l).ev z
  | .B => (sel w.c l).ev z
  | .R => (sel w.r l).ev z
  | .Z => (sel w.z l).ev z
  | .TC => w.s*(z+z^2)-w.t*(2+z-z^2)
  | .TD => w.s*(z+z^2)+w.t*(2+z-z^2)
  | .TA => (sel w.b l).ev z
  | .TB => (sel w.d l).ev z
  | .TP => (sel w.w l).ev z

/-- Quadratic forms with their exact directional derivatives. -/
inductive Q
  | m : Slot → Slot → Q
  | add : Q → Q → Q
  | sub : Q → Q → Q
  | times : ℂ → Q → Q

instance : Add Q := ⟨Q.add⟩
instance : Sub Q := ⟨Q.sub⟩
instance : SMul ℂ Q := ⟨Q.times⟩
theorem addQ (p q : Q) : p+q = Q.add p q := rfl
theorem subQ (p q : Q) : p-q = Q.sub p q := rfl
theorem scaleQ (k : ℂ) (p : Q) : k • p = Q.times k p := rfl

def Q.value : Q → Vec → ℂ
  | .m i j, a => a i * a j
  | .add p q, a => p.value a + q.value a
  | .sub p q, a => p.value a - q.value a
  | .times k p, a => k*p.value a

def Q.dir : Q → Vec → Vec → ℂ
  | .m i j, a, t => a i * t j + a j * t i
  | .add p q, a, t => p.dir a t + q.dir a t
  | .sub p q, a, t => p.dir a t - q.dir a t
  | .times k p, a, t => k*p.dir a t

theorem Q.expansion (q : Q) (a t : Vec) (s : ℂ) :
    q.value (fun i => a i + s*t i) = q.value a + s*q.dir a t + s^2*q.value t := by
  induction q <;> simp only [value,dir, *] <;> ring

theorem Q.sub_dir (q : Q) (a t w : Vec) :
    q.dir a (fun i => t i - w i) = q.dir a t - q.dir a w := by
  induction q <;> simp only [dir, *] <;> ring

abbrev mon := Q.m
def Xi := mon .u .Z - mon .v .TC - mon .v .TD
def Vstar := mon .v .Y - mon .v .Z + mon .h .X + mon .h .Y -
    mon .u .TC - mon .u .TD
def q1 := mon .y .y - mon .h .y
def q2 := mon .h .Z - mon .u .x - mon .v .X - mon .v .Y + mon .x .y
def q3 := mon .Y .Y - (2:ℂ) • mon .x .TD - Xi - mon .h .h
def q4 := mon .Z .Z + Xi - mon .x .TC + mon .x .TD - Vstar - mon .Z .Y +
    mon .Z .X + mon .h .v - mon .X .X - (2:ℂ) • mon .X .Y - mon .Y .Y +
    mon .TC .TC + (2:ℂ) • mon .TC .TD + mon .TD .TD
def q5 (a b : Slot) := mon .h b - mon .u a
def q6 (a b : Slot) := mon .X b + mon .Y b - mon .TC a - mon .TD a
def q9 := mon .A .A + mon .B .B - (2:ℂ) • (mon .X .A + mon .x .TA +
    mon .X .B + mon .x .TB) + (4:ℂ) • mon .h .h + (5:ℂ) • (mon .h .Y - mon .u .x) -
    (2:ℂ) • mon .h .x - mon .x .Y + mon .u .x - (4:ℂ) • (mon .h .y + mon .y .Y) -
    mon .h .R + mon .u .y - mon .Y .R + mon .x .TP + mon .y .TD
def q10 := mon .R .R - (2:ℂ) • mon .y .TP - mon .u .R + mon .h .TP -
    (4:ℂ) • mon .A .A + (8:ℂ) • (mon .X .A + mon .x .TA) - (8:ℂ) • mon .h .h -
    (12:ℂ) • (mon .h .Y - mon .u .x) + (6:ℂ) • (mon .h .x + mon .x .Y - mon .u .x) +
    (8:ℂ) • mon .h .y + (12:ℂ) • mon .y .Y
def W := mon .A .TA + mon .B .TB - (2:ℂ) • (mon .TC .A + mon .TC .B) +
    (4:ℂ) • mon .h .u + (5:ℂ) • mon .h .TD - (2:ℂ) • mon .x .u - mon .x .TD -
    (4:ℂ) • (mon .y .u + mon .y .TD) - mon .h .TP - mon .Y .TP
def Irep := mon .h .TD - mon .X .TC
def Jrep := mon .Y .TC - mon .X .TD
def yr := mon .u .R - mon .h .TP
def yd := mon .R .TD - mon .Y .TP
def q11 := mon .TA .TA + mon .TB .TB - (2:ℂ) • (mon .TC .TA + mon .TC .TB) +
    (4:ℂ) • mon .u .u + (5:ℂ) • mon .u .TD - (2:ℂ) • Xi - Jrep + Irep -
    (4:ℂ) • (yr + yd) - mon .u .TP - mon .TD .TP + (4:ℂ) • W
def qK2 := mon .TP .TP - (4:ℂ) • mon .TA .TA + (8:ℂ) • mon .TC .TA -
    (8:ℂ) • mon .u .u - (12:ℂ) • mon .u .TD + (6:ℂ) • (Xi + Jrep - Irep) +
    (8:ℂ) • yr + (12:ℂ) • yd - (12:ℂ) • W
def q12 := qK2 + (3:ℂ) • q11

def dot (j : JRow) (a : Vec) :=
  j.h*a .h + j.u*a .u + j.v*a .v + j.x*a .x + j.y*a .y +
  j.X*a .X + j.Y*a .Y + j.A*a .A + j.B*a .B + j.R*a .R +
  j.Z*a .Z + j.TC*a .TC + j.TD*a .TD + j.TA*a .TA + j.TB*a .TB + j.TP*a .TP

def asJ (a : Vec) : JRow :=
  ⟨a .h,a .u,a .v,a .x,a .y,a .X,a .Y,a .A,a .B,a .R,a .Z,a .TC,a .TD,a .TA,a .TB,a .TP⟩

theorem translated (q : Q) (w : Vec) :
    ∃ r : Vec, ∀ a : Vec, q.dir a w = dot (asJ r) a := by
  induction q with
  | m i j =>
      have atom (i : Slot) (a : Vec) : dot (asJ fun s => if s=i then 1 else 0) a = a i := by
        cases i <;> simp [asJ,dot]
      refine ⟨fun s => w j*(if s=i then 1 else 0) + w i*(if s=j then 1 else 0), ?_⟩
      intro a
      have hi := atom i a
      have hj := atom j a
      simp only [Q.dir, asJ, dot] at hi hj ⊢
      linear_combination -w j*hi - w i*hj
  | add p q ih jh =>
      obtain ⟨r,hr⟩ := ih
      obtain ⟨s,hs⟩ := jh
      refine ⟨fun i => r i + s i, ?_⟩
      intro a; rw [Q.dir,hr,hs]; simp only [dot,asJ]; ring
  | sub p q ih jh =>
      obtain ⟨r,hr⟩ := ih
      obtain ⟨s,hs⟩ := jh
      refine ⟨fun i => r i - s i, ?_⟩
      intro a; rw [Q.dir,hr,hs]; simp only [dot,asJ]; ring
  | times k p ih =>
      obtain ⟨r,hr⟩ := ih
      refine ⟨fun i => k*r i, ?_⟩
      intro a; rw [Q.dir,hr]; simp only [dot,asJ]; ring

abbrev Variations := Label → ℂ → Vec
def realizes (t : Variations) (q : Q) : Prop :=
  ∃ j : JRow, ∀ l z, z^4=1 → ∀ h u v, dot j (lift l z h u v) =
    q.dir (lift l z h u v) (t l z)

def difference (t : Variations) (w : Vec) : Variations := fun l z i => t l z i - w i

theorem shift {t : Variations} {q : Q} (h : realizes t q) (w : Vec) : realizes (difference t w) q := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨r,hr⟩ := translated q w
  refine ⟨⟨j.h-r .h,j.u-r .u,j.v-r .v,j.x-r .x,j.y-r .y,j.X-r .X,j.Y-r .Y,j.A-r .A,
    j.B-r .B,j.R-r .R,j.Z-r .Z,j.TC-r .TC,j.TD-r .TD,j.TA-r .TA,j.TB-r .TB,j.TP-r .TP⟩,?_⟩
  intro l z hz a b c
  unfold difference
  rw [Q.sub_dir,hr,← hj l z hz]
  simp only [dot,asJ]; ring

def signal (r : Row) (s z h u v : ℂ) :=
  h*r.h.ev z + u*r.u.ev z + v*s*(z+z^2)

def pick (a b c : Row) : Label → Row
  | .o => a
  | .x => b
  | .y => c

theorem row_at (j : JRow) (x y o k : ℂ) (r : Row) (s : ℂ)
    (hr : ∀ z : ℂ, z^4=1 → ∀ h u v, dot j (liftAt x y o k z h u v) = signal r s z h u v) :
    observed j x y o k = r ∧ j.Z = s ∧ j.v = 0 := by
  have eqH : (observed j x y o k).h = r.h := by
    apply determines
    intro z hz
    have h := hr z hz 1 0 0
    simp only [signal,one_mul,zero_mul,add_zero,dot,liftAt] at h
    rw [←h]; simp only [observed,ev]; ring
  have eqU : (observed j x y o k).u = r.u := by
    apply determines
    intro z hz
    have h := hr z hz 0 1 0
    simp only [signal,one_mul,zero_mul,add_zero,zero_add,dot,liftAt] at h
    rw [←h]; simp only [observed,ev]; ring
  have hp := hr 1 (by ring) 0 0 1
  have hm := hr (-1) (by ring) 0 0 1
  simp only [signal,dot,liftAt] at hp hm
  have hz : j.Z = s := by linear_combination (hp-hm)/2
  have hv : j.v = 0 := by linear_combination hm
  exact ⟨by cases r; exact (Row.mk.injEq ..).mpr ⟨eqH,eqU⟩, hz,hv⟩

def emits (q : Q) (t : Variations) (a b c : Row) (s : ℂ) : Prop :=
  ∀ l z, z^4=1 → ∀ h u v, q.dir (lift l z h u v) (t l z) = signal (pick a b c l) s z h u v

theorem projected {t : Variations} {q : Q} {a b c : Row} {s : ℂ} (hq : realizes t q)
    (he : emits q t a b c s) : represented a b c s := by
  obtain ⟨j,hj⟩ := hq
  have aux (l : Label) (z : ℂ) (hz : z^4=1) (h u v : ℂ) :=
    (hj l z hz h u v).trans (he l z hz h u v)
  have ho := row_at j 0 0 1 2 a s (aux .o)
  have hx := row_at j 1 0 0 1 b s (aux .x)
  have hy := row_at j 0 1 0 0 c s (aux .y)
  exact ⟨j,ho.1,hx.1,hy.1,ho.2.1⟩

theorem ev_neg (p : Poly) (z : ℂ) : (-p).ev z = -p.ev z := by simp only [neg,ev]; ring
theorem ev_m (z : ℂ) : m.ev z = z+z^2 := by simp [m,ev]
theorem ev_L (z : ℂ) : L.ev z = 2+z-z^2 := by simp [L,ev]; ring
theorem ev_const (a z : ℂ) : (const a).ev z = a := by simp [const,ev]

def firstGone (w : Vars) := w.p=0 ∧ w.u=0 ∧ w.s=0 ∧ w.t=0 ∧ w.ξ=zeroThree ∧ w.z=zeroThree
def middleGone (w : Vars) := w.b=zeroThree ∧ w.d=zeroThree
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000 in
theorem emit1 (w : Vars) :
    emits q1 (tangent w)
      (first1 0 w.η.o) (first1 0 w.η.x) (first1 1 w.η.y) 0 := by
  intro l z hz h u v
  cases l <;>
    simp only [q1, first1, N, mon, addQ, subQ, scaleQ, Q.dir,
      lift,liftAt,Lab,sel,pick,signal,tangent,
      ev_C _ _ hz,ev_D _ _ hz,ev_add,ev_sub,ev_scale,ev_neg,ev_m,ev_L,ev_const,ev_m2 _ hz,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero] <;>
    ring

set_option maxHeartbeats 5000000 in
theorem emit2 (w : Vars) :
    emits q2 (tangent w)
      (first2 0 0 w.ξ.o w.η.o w.z.o) (first2 1 0 w.ξ.x w.η.x w.z.x) (first2 0 1 w.ξ.y w.η.y w.z.y) (-2*w.p) := by
  intro l z hz h u v
  cases l <;>
    simp only [q2, first2, N, mon, addQ, subQ, scaleQ, Q.dir,
      lift,liftAt,Lab,sel,pick,signal,tangent,
      ev_C _ _ hz,ev_D _ _ hz,ev_add,ev_sub,ev_scale,ev_neg,ev_m,ev_L,ev_const,ev_m2 _ hz,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero] <;>
    ring

set_option maxHeartbeats 5000000 in
theorem emit3 (w : Vars) :
    emits q3 (tangent w)
      (first3 w.p w.u w.s w.t 0 w.ξ.o w.z.o) (first3 w.p w.u w.s w.t 1 w.ξ.x w.z.x) (first3 w.p w.u w.s w.t 0 w.ξ.y w.z.y) (2*w.s) := by
  intro l z hz h u v
  cases l <;>
    simp only [q3, Xi, first3, N, mon, addQ, subQ, scaleQ, Q.dir,
      lift,liftAt,Lab,sel,pick,signal,tangent,
      ev_C _ _ hz,ev_D _ _ hz,ev_add,ev_sub,ev_scale,ev_neg,ev_m,ev_L,ev_const,ev_m2 _ hz,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero] <;>
    ring

set_option maxHeartbeats 5000000 in
theorem emit4 (w : Vars) :
    emits q4 (tangent w)
      (first4 w.p w.u w.s w.t 0 w.ξ.o w.z.o) (first4 w.p w.u w.s w.t 1 w.ξ.x w.z.x) (first4 w.p w.u w.s w.t 0 w.ξ.y w.z.y) (-w.p-5*w.u-2*w.s) := by
  intro l z hz h u v
  cases l <;>
    simp only [q4, Xi, Vstar, first4, N, mon, addQ, subQ, scaleQ, Q.dir,
      lift,liftAt,Lab,sel,pick,signal,tangent,
      ev_C _ _ hz,ev_D _ _ hz,ev_add,ev_sub,ev_scale,ev_neg,ev_m,ev_L,ev_const,ev_m2 _ hz,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero] <;>
    linear_combination 2*w.u*v*hz

set_option maxHeartbeats 5000000 in
theorem emit5 (w : Vars) (f : firstGone w) :
    emits (q5 .A .TA) (tangent w)
      (⟨w.b.o,-w.a.o⟩) (⟨w.b.x,-w.a.x⟩) (⟨w.b.y,-w.a.y⟩) 0 := by
  obtain ⟨hp,hu,hs,ht,hx,hz0⟩ := f
  intro l z hz h u v
  cases l <;>
    simp only [q5, N, mon, addQ, subQ, scaleQ, Q.dir,
      lift,liftAt,Lab,sel,pick,signal,tangent,hp,hu,hs,ht,hx,hz0,zeroThree,
      ev_C _ _ hz,ev_D _ _ hz,ev_add,ev_sub,ev_scale,ev_neg,ev_m,ev_L,ev_const,ev_m2 _ hz,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero] <;>
    ring

set_option maxHeartbeats 5000000 in
theorem emit6 (w : Vars) (f : firstGone w) :
    emits (q6 .A .TA) (tangent w)
      (⟨M w.b.o,-M w.a.o⟩) (⟨M w.b.x,-M w.a.x⟩) (⟨M w.b.y,-M w.a.y⟩) 0 := by
  obtain ⟨hp,hu,hs,ht,hx,hz0⟩ := f
  intro l z hz h u v
  cases l <;>
    simp only [q6, M, N, mon, addQ, subQ, scaleQ, Q.dir,
      lift,liftAt,Lab,sel,pick,signal,tangent,hp,hu,hs,ht,hx,hz0,zeroThree,
      ev_C _ _ hz,ev_D _ _ hz,ev_add,ev_sub,ev_scale,ev_neg,ev_m,ev_L,ev_const,ev_m2 _ hz,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero] <;>
    ring

set_option maxHeartbeats 5000000 in
theorem emit7 (w : Vars) (f : firstGone w) :
    emits (q5 .B .TB) (tangent w)
      (⟨w.d.o,-w.c.o⟩) (⟨w.d.x,-w.c.x⟩) (⟨w.d.y,-w.c.y⟩) 0 := by
  obtain ⟨hp,hu,hs,ht,hx,hz0⟩ := f
  intro l z hz h u v
  cases l <;>
    simp only [q5, N, mon, addQ, subQ, scaleQ, Q.dir,
      lift,liftAt,Lab,sel,pick,signal,tangent,hp,hu,hs,ht,hx,hz0,zeroThree,
      ev_C _ _ hz,ev_D _ _ hz,ev_add,ev_sub,ev_scale,ev_neg,ev_m,ev_L,ev_const,ev_m2 _ hz,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero] <;>
    ring

set_option maxHeartbeats 5000000 in
theorem emit8 (w : Vars) (f : firstGone w) :
    emits (q6 .B .TB) (tangent w)
      (⟨M w.d.o,-M w.c.o⟩) (⟨M w.d.x,-M w.c.x⟩) (⟨M w.d.y,-M w.c.y⟩) 0 := by
  obtain ⟨hp,hu,hs,ht,hx,hz0⟩ := f
  intro l z hz h u v
  cases l <;>
    simp only [q6, M, N, mon, addQ, subQ, scaleQ, Q.dir,
      lift,liftAt,Lab,sel,pick,signal,tangent,hp,hu,hs,ht,hx,hz0,zeroThree,
      ev_C _ _ hz,ev_D _ _ hz,ev_add,ev_sub,ev_scale,ev_neg,ev_m,ev_L,ev_const,ev_m2 _ hz,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero] <;>
    ring

set_option maxHeartbeats 5000000 in
theorem emit9 (w : Vars) (f : firstGone w) (g : middleGone w) :
    emits q9 (tangent w)
      (L₁ 0 0 1 w.a.o w.c.o w.η.o w.r.o w.w.o) (L₁ 1 0 0 w.a.x w.c.x w.η.x w.r.x w.w.x) (L₁ 0 1 0 w.a.y w.c.y w.η.y w.r.y w.w.y) 0 := by
  obtain ⟨hp,hu,hs,ht,hx,hz0⟩ := f
  obtain ⟨hb,hd⟩ := g
  intro l z hz h u v
  cases l <;>
    simp only [q9, L₁, R, N, mon, addQ, subQ, scaleQ, Q.dir,
      lift,liftAt,Lab,sel,pick,signal,tangent,hp,hu,hs,ht,hx,hz0,zeroThree,hb,hd,
      ev_C _ _ hz,ev_D _ _ hz,ev_add,ev_sub,ev_scale,ev_neg,ev_m,ev_L,ev_const,ev_m2 _ hz,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero] <;>
    ring

set_option maxHeartbeats 5000000 in
theorem emit10 (w : Vars) (f : firstGone w) (g : middleGone w) :
    emits q10 (tangent w)
      (L₂ 0 0 2 w.a.o w.η.o w.r.o w.w.o) (L₂ 1 0 1 w.a.x w.η.x w.r.x w.w.x) (L₂ 0 1 0 w.a.y w.η.y w.r.y w.w.y) 0 := by
  obtain ⟨hp,hu,hs,ht,hx,hz0⟩ := f
  obtain ⟨hb,hd⟩ := g
  intro l z hz h u v
  cases l <;>
    simp only [q10, L₂, R, N, mon, addQ, subQ, scaleQ, Q.dir,
      lift,liftAt,Lab,sel,pick,signal,tangent,hp,hu,hs,ht,hx,hz0,zeroThree,hb,hd,
      ev_C _ _ hz,ev_D _ _ hz,ev_add,ev_sub,ev_scale,ev_neg,ev_m,ev_L,ev_const,ev_m2 _ hz,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero] <;>
    ring

set_option maxHeartbeats 5000000 in
theorem emit11 (w : Vars) (f : firstGone w) (g : middleGone w) :
    emits q11 (tangent w)
      (K₁ 0 1 w.a.o w.c.o w.η.o w.r.o w.w.o) (K₁ 0 0 w.a.x w.c.x w.η.x w.r.x w.w.x) (K₁ 1 0 w.a.y w.c.y w.η.y w.r.y w.w.y) 0 := by
  obtain ⟨hp,hu,hs,ht,hx,hz0⟩ := f
  obtain ⟨hb,hd⟩ := g
  intro l z hz h u v
  cases l <;>
    simp only [q11, Irep, Jrep, Xi, yr, yd, W, K₁, R, N, mon, addQ, subQ, scaleQ, Q.dir,
      lift,liftAt,Lab,sel,pick,signal,tangent,hp,hu,hs,ht,hx,hz0,zeroThree,hb,hd,
      ev_C _ _ hz,ev_D _ _ hz,ev_add,ev_sub,ev_scale,ev_neg,ev_m,ev_L,ev_const,ev_m2 _ hz,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero] <;>
    ring

set_option maxHeartbeats 5000000 in
theorem emit12 (w : Vars) (f : firstGone w) (g : middleGone w) :
    emits q12 (tangent w)
      (K₂plus 2 w.r.o w.w.o) (K₂plus 1 w.r.x w.w.x) (K₂plus 0 w.r.y w.w.y) 0 := by
  obtain ⟨hp,hu,hs,ht,hx,hz0⟩ := f
  obtain ⟨hb,hd⟩ := g
  intro l z hz h u v
  cases l <;>
    simp only [q12, qK2, q11, Irep, Jrep, Xi, yr, yd, W, K₂plus, R, N, mon, addQ, subQ, scaleQ, Q.dir,
      lift,liftAt,Lab,sel,pick,signal,tangent,hp,hu,hs,ht,hx,hz0,zeroThree,hb,hd,
      ev_C _ _ hz,ev_D _ _ hz,ev_add,ev_sub,ev_scale,ev_neg,ev_m,ev_L,ev_const,ev_m2 _ hz,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero] <;>
    ring

set_option linter.unusedSimpArgs true

set_option maxHeartbeats 1000000 in
theorem cubic (w : Vars) (f : firstGone w) (h : realizes (tangent w) q11) :
    ((4:ℂ) • C w.b.o).c3 = 0 ∧ ((4:ℂ) • C w.d.y).c3 = 0 := by
  obtain ⟨hp,hu,hs,ht,hx,hz0⟩ := f
  obtain ⟨j,hj⟩ := h
  have ho : (observed j 0 0 1 2).h = (4:ℂ) • C w.b.o := by
    apply determines
    intro z hz
    have he := hj .o z hz 1 0 0
    rw [ev_scale,ev_C _ _ hz]
    simp only [q11,Irep,Jrep,Xi,yr,yd,W,mon,addQ,subQ,scaleQ,Q.dir,
      lift,liftAt,Lab,sel,dot,tangent,hp,hu,hs,ht,hx,hz0,zeroThree,ev_const,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,sub_zero,zero_sub] at he
    simp only [observed,ev] at he ⊢
    linear_combination he
  have hy : (observed j 0 1 0 0).h = (4:ℂ) • C w.d.y := by
    apply determines
    intro z hz
    have he := hj .y z hz 1 0 0
    rw [ev_scale,ev_C _ _ hz]
    simp only [q11,Irep,Jrep,Xi,yr,yd,W,mon,addQ,subQ,scaleQ,Q.dir,
      lift,liftAt,Lab,sel,dot,tangent,hp,hu,hs,ht,hx,hz0,zeroThree,ev_const,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,sub_zero,zero_sub] at he
    simp only [observed,ev] at he ⊢
    linear_combination he
  exact ⟨congrArg Poly.c3 ho.symm,congrArg Poly.c3 hy.symm⟩

def exactRows (t : Variations) : Prop :=
    realizes t q1 ∧
    realizes t q2 ∧
    realizes t q3 ∧
    realizes t q4 ∧
    realizes t (q5 .A .TA) ∧
    realizes t (q6 .A .TA) ∧
    realizes t (q5 .B .TB) ∧
    realizes t (q6 .B .TB) ∧
    realizes t q9 ∧
    realizes t q10 ∧
    realizes t q11 ∧
    realizes t q12

theorem rows_shift {t : Variations} (h : exactRows t) (w : Vec) :
    exactRows (difference t w) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
  exact ⟨shift h1 w,
    shift h2 w,
    shift h3 w,
    shift h4 w,
    shift h5 w,
    shift h6 w,
    shift h7 w,
    shift h8 w,
    shift h9 w,
    shift h10 w,
    shift h11 w,
    shift h12 w⟩

def centered (v : Vars) :=
  v.ξ.o.c0=0 ∧ v.η.o.c0=0 ∧ v.z.o.c0=0 ∧ v.a.y.c0=0 ∧ v.b.y.c0=0 ∧
    v.c.y.c0=0 ∧ v.d.y.c0=0 ∧ v.r.o.c0=0 ∧ v.w.o.c0=0

set_option maxHeartbeats 2000000 in
theorem normalized (w : Vars) (hc : centered w) (h : exactRows (tangent w)) : w = zeroVars := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
  have r1 := projected h1 (emit1 w)
  have r2 := projected h2 (emit2 w)
  have r3 := projected h3 (emit3 w)
  have r4 := projected h4 (emit4 w)
  have f : firstGone w := by
    obtain ⟨hp,hu,hs,ht,xo,xx,xy,zo,zx,zy,_⟩ :=
      first w.p w.u w.s w.t w.ξ.o w.ξ.x w.ξ.y w.η.o w.η.x w.η.y w.z.o w.z.x w.z.y
        hc.1 hc.2.1 hc.2.2.1 r1.rule_of r2.rule_of r3.rule_of r4.rule_of
    exact ⟨hp,hu,hs,ht,Three.isZero w.ξ xo xx xy,Three.isZero w.z zo zx zy⟩
  have r5 := projected h5 (emit5 w f)
  have r6 := projected h6 (emit6 w f)
  have r7 := projected h7 (emit7 w f)
  have r8 := projected h8 (emit8 w f)
  obtain ⟨hbo,hdy⟩ := cubic w f h11
  have g : middleGone w := by
    obtain ⟨_,_,_,ha,hb,hc',hd,_⟩ := hc
    obtain ⟨B,A,_,_,_,bo,bx,byy⟩ := middle _ _ _ _ _ _ ha hb r5.rule_of r6.rule_of
    obtain ⟨D,E,_,_,_,do',dx,dy⟩ := middle _ _ _ _ _ _ hc' hd r7.rule_of r8.rule_of
    obtain ⟨rfl,rfl⟩ := killMiddle B D (by rw [← bo]; exact hbo) (by rw [← dy]; exact hdy)
    simp only [midB_zero] at bo bx byy do' dx dy
    exact ⟨Three.isZero w.b bo bx byy, Three.isZero w.d do' dx dy⟩
  exact all_zero w ⟨hc,r1,r2,r3,r4,⟨r5,r6⟩,⟨r7,r8⟩,hbo,hdy,
    projected h9 (emit9 w f g), projected h10 (emit10 w f g),
    projected h11 (emit11 w f g), projected h12 (emit12 w f g)⟩

#print axioms normalized

open Complex

noncomputable def interp (f : ℂ → ℂ) : Poly :=
  ⟨(f 1+f (-1)+f I+f (-I))/4,
   (f 1-f (-1)-I*(f I-f (-I)))/4,
   (f 1+f (-1)-f I-f (-I))/4,
   (f 1-f (-1)+I*(f I-f (-I)))/4⟩

theorem interp_eval (f : ℂ → ℂ) (z : ℂ) (hz : z^4 = 1) :
    (interp f).ev z = f z := by
  have h : (z-1)*(z+1)*((z-I)*(z+I))=0 := by
    linear_combination hz - (z^2-1)*I_sq
  simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at h
  rcases h with ((rfl|rfl)|(rfl|rfl))
  · simp only [ev,interp]; ring
  · simp only [ev,interp]; ring
  · have i3 : I^3 = -I := by rw [pow_succ,I_sq,neg_one_mul]
    simp only [ev,interp,I_sq,i3]
    linear_combination -(f I-f (-I))*I_sq/2
  · have i3 : (-I)^3 = I := by rw [pow_succ,neg_sq,I_sq]; ring
    simp only [ev,interp,neg_sq,I_sq,i3]
    linear_combination (f I-f (-I))*I_sq/2

abbrev Profile := Label → ℂ → ℂ

def affine (f g : Profile) (a b c d : ℂ) :=
  ∀ l z, z^4=1 →
    f l z+g l z = a+b*(z+z^2) ∧
    (z+z^2)*(f l z-g l z)-g l z = c+d*(z+z^2)

theorem affine_at {f g : Profile} {a b c d : ℂ} (h : affine f g a b c d)
    (l : Label) (z : ℂ) (hz : z^4=1) :
    let p := b/2
    let u := (a+2*c-d-p)/5
    f l z = (a+c)+p*(z+z^2)-u*(2+z-z^2) ∧ g l z = -c+p*(z+z^2)+u*(2+z-z^2) := by
  have h1 : interp (f l) + interp (g l) = const a + b • m := by
    apply determines
    intro e he
    simp only [ev_add,ev_const,ev_scale,ev_m,interp_eval _ _ he]
    exact (h l e he).1
  have h2 : M (interp (f l) - interp (g l)) - interp (g l) = const c + d • m := by
    apply determines
    intro e he
    simp only [M,ev_add,ev_C _ _ he,ev_D _ _ he,ev_sub,ev_const,ev_scale,ev_m,interp_eval _ _ he]
    rw [←add_mul]
    exact (h l e he).2
  obtain ⟨h3,h4⟩ := affine_pair _ _ _ _ _ _ h1 h2
  have h5 := congrArg (fun p : Poly => p.ev z) h3
  have h6 := congrArg (fun p : Poly => p.ev z) h4
  simp only [ev_add,ev_sub,ev_scale,ev_m,ev_L,ev_const,interp_eval _ _ hz] at h5 h6
  exact ⟨h5,h6⟩

def coord (t : Variations) (i : Slot) : Profile := fun l z => t l z i
def Xprime (t : Variations) : Profile := fun l z => t l z .X + t l z .Z
def Yprime (t : Variations) : Profile := fun l z => t l z .Y - t l z .Z

noncomputable def constantAt (t : Variations) (i : Slot) (l : Label) : ℂ :=
  (interp (coord t i l)).c0

noncomputable def reduced (t : Variations) (i : Slot) (l : Label) : Three :=
  ⟨interp (coord t i .o) - const (constantAt t i l),
   interp (coord t i .x) - const (constantAt t i l),
   interp (coord t i .y) - const (constantAt t i l)⟩

theorem reduced_eval (t : Variations) (i : Slot) (m l : Label) (z : ℂ) (hz : z^4=1) :
    (sel (reduced t i m) l).ev z = t l z i - constantAt t i m := by
  cases l <;> simp only [sel,reduced,ev_sub,ev_const,interp_eval _ _ hz] <;> rfl

noncomputable def normalizedVars (t : Variations) (a b c d e f g k : ℂ) : Vars :=
  ⟨b/2,(a+2*c-d-b/2)/5,f/2,(e+2*g-k-f/2)/5,
   reduced t .x .o, reduced t .y .o, reduced t .Z .o,
   reduced t .A .y, reduced t .TA .y, reduced t .B .y, reduced t .TB .y,
   reduced t .R .o, reduced t .TP .o⟩

theorem centered_normalizedVars (t : Variations) (a b c d e f g k : ℂ) :
    centered (normalizedVars t a b c d e f g k) := by
  simp only [centered,normalizedVars,reduced,constantAt,sub,const,sub_self,true_and]

noncomputable def origin (t : Variations) (a c e g : ℂ) : Vec
  | .h | .u | .v => 0
  | .X => a+c-constantAt t .Z .o
  | .Y => -c+constantAt t .Z .o
  | .TC => e+g
  | .TD => -g
  | .A => constantAt t .A .y
  | .B => constantAt t .B .y
  | .TA => constantAt t .TA .y
  | .TB => constantAt t .TB .y
  | .x => constantAt t .x .o
  | .y => constantAt t .y .o
  | .Z => constantAt t .Z .o
  | .R => constantAt t .R .o
  | .TP => constantAt t .TP .o

def vertical (t : Variations) :=
  ∀ l z, z^4=1 → t l z .h = 0 ∧ t l z .u = 0 ∧ t l z .v = 0

theorem normalize_at (t : Variations) (ht : vertical t) {a b c d e f g k : ℂ}
    (h1 : affine (Xprime t) (Yprime t) a b c d)
    (h2 : affine (coord t .TC) (coord t .TD) e f g k)
    (l : Label) (z : ℂ) (hz : z^4=1) :
    difference t (origin t a c e g) l z = tangent (normalizedVars t a b c d e f g k) l z := by
  obtain ⟨hx,hy⟩ := affine_at h1 l z hz
  obtain ⟨hl,hn⟩ := affine_at h2 l z hz
  obtain ⟨hh,hu,hv⟩ := ht l z hz
  simp only [Xprime,Yprime,coord] at hx hy hl hn
  funext i
  cases i <;> simp only [difference,origin,tangent,normalizedVars,reduced_eval _ _ _ _ _ hz,
    hh,hu,hv,hl,hn,sub_zero]
  · linear_combination hx
  · linear_combination hy
  · ring
  · ring

def atContacts (t w : Variations) := ∀ l z, z^4=1 → t l z = w l z

theorem replace_rows {t w : Variations} (e : atContacts t w) (h : exactRows t) : exactRows w := by
  have hr {q : Q} (s : realizes t q) : realizes w q := by
    obtain ⟨j,hj⟩ := s
    refine ⟨j,?_⟩
    intro l z hz
    rw [←e l z hz]
    exact hj l z hz
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
  exact ⟨hr h1,hr h2,hr h3,hr h4,hr h5,hr h6,hr h7,hr h8,hr h9,hr h10,hr h11,hr h12⟩

/-- Section 10.4. For the twelve exact quadrics at the specialized parameters,
the four affine conditions together with the row equations force the
same translation at all twelve contacts. -/
theorem compatibility (t : Variations) (ht : vertical t) (h : exactRows t)
    (h1 : ∃ a b c d, affine (Xprime t) (Yprime t) a b c d)
    (h2 : ∃ e f g k, affine (coord t .TC) (coord t .TD) e f g k) :
    ∃ w : Vec, w .h=0 ∧ w .u=0 ∧ w .v=0 ∧ ∀ l z, z^4=1 → t l z = w := by
  obtain ⟨a,b,c,d,h1⟩ := h1
  obtain ⟨e,f,g,k,h2⟩ := h2
  let w := origin t a c e g
  let V := normalizedVars t a b c d e f g k
  have hc : atContacts (difference t w) (tangent V) := normalize_at t ht h1 h2
  have hr := replace_rows hc (rows_shift h w)
  have hv : V = zeroVars := normalized V (centered_normalizedVars t a b c d e f g k) hr
  refine ⟨w,rfl,rfl,rfl,?_⟩
  intro l z hz
  funext i
  apply sub_eq_zero.mp
  change difference t w l z i = 0
  rw [hc l z hz,hv]
  cases l <;> cases i <;> simp [zeroVars,tangent,zeroThree,sel,ev_const]

#print axioms Q.expansion
#print axioms compatibility

/-- All contact evaluations determine a linear functional. -/
theorem span (j : JRow)
    (h : ∀ l z, z^4=1 → ∀ a b c, dot j (lift l z a b c) = 0) :
    j = ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  have he (l : Label) (z : ℂ) (hz : z^4=1) (a b c : ℂ) :
      dot j (lift l z a b c) = signal ⟨const 0,const 0⟩ 0 z a b c := by
    rw [h l z hz]
    simp [signal,ev_const]
  have ho := row_at j 0 0 1 2 ⟨const 0,const 0⟩ 0 (he .o)
  have hx := row_at j 1 0 0 1 ⟨const 0,const 0⟩ 0 (he .x)
  have hy := row_at j 0 1 0 0 ⟨const 0,const 0⟩ 0 (he .y)
  exact recover j ho.1 hx.1 hy.1 ho.2.2 ho.2.1

/-- If the variations have common value w, the corresponding linear row
must equal the derivative with respect to translation by w on every input. -/
theorem forced_row (t : Variations) (w : Vec)
    (hw : ∀ l z, z^4=1 → t l z = w)
    (q : Q) (j : JRow)
    (hj : ∀ l z, z^4=1 → ∀ a b c, dot j (lift l z a b c) =
        q.dir (lift l z a b c) (t l z)) (input : Vec) :
    dot j input = q.dir input w := by
  obtain ⟨r,hr⟩ := translated q w
  let d : JRow := ⟨j.h-r .h,j.u-r .u,j.v-r .v,j.x-r .x,j.y-r .y,j.X-r .X,j.Y-r .Y,j.A-r .A,
    j.B-r .B,j.R-r .R,j.Z-r .Z,j.TC-r .TC,j.TD-r .TD,j.TA-r .TA,j.TB-r .TB,j.TP-r .TP⟩
  have sub_d (a : Vec) : dot d a = dot j a - q.dir a w := by
    rw [hr]
    simp only [dot,d,asJ]; ring
  have hzero : d = ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    apply span
    intro l z hz a b c
    rw [sub_d,hj l z hz,hw l z hz,sub_self]
  apply sub_eq_zero.mp
  rw [←sub_d,hzero]
  simp [dot]

/-- The affine coefficients introduce no extra freedom. -/
theorem affine_unique_coeffs {f g : Profile} {a b c d e r s t : ℂ}
    (h : affine f g a b c d) (k : affine f g e r s t) :
    a=e ∧ b=r ∧ c=s ∧ d=t := by
  have hp := h .o 1 (by ring)
  have hn := h .o (-1) (by ring)
  have kp := k .o 1 (by ring)
  have kn := k .o (-1) (by ring)
  exact ⟨by linear_combination kn.1 - hn.1, by linear_combination (kp.1-hp.1-kn.1+hn.1)/2,
    by linear_combination kn.2 - hn.2, by linear_combination (kp.2-hp.2-kn.2+hn.2)/2⟩

/-- Exact characterization for the specialization, including the converse. -/
theorem compatibility_iff (t : Variations) (ht : vertical t) :
    (exactRows t ∧ (∃ a b c d, affine (Xprime t) (Yprime t) a b c d) ∧
     (∃ e f g k, affine (coord t .TC) (coord t .TD) e f g k)) ↔
    ∃ w : Vec, w .h=0 ∧ w .u=0 ∧ w .v=0 ∧ ∀ l z, z^4=1 → t l z = w := by
  constructor
  · rintro ⟨hh,hx,hl⟩
    exact compatibility t ht hh hx hl
  rintro ⟨w,_,_,_,hw⟩
  have hq (q : Q) : realizes t q := by
    obtain ⟨r,hr⟩ := translated q w
    refine ⟨asJ r,?_⟩
    intro l z hz a b c
    rw [hw l z hz,hr]
  refine ⟨⟨hq _,hq _,hq _,hq _,hq _,hq _,hq _,hq _,hq _,hq _,hq _,hq _⟩,?_,?_⟩
  · refine ⟨w .X+w .Y,0,w .Z-w .Y,w .X-w .Y+2*w .Z,?_⟩
    intro l z hz
    simp only [Xprime,Yprime,hw l z hz]
    constructor <;> ring
  · refine ⟨w .TC+w .TD,0,-w .TD,w .TC-w .TD,?_⟩
    intro l z hz
    simp only [coord,hw l z hz]
    constructor <;> ring

#print axioms span
#print axioms forced_row
#print axioms affine_unique_coeffs
#print axioms compatibility_iff
end Special
end C2.Compatibility
