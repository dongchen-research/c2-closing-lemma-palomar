module

public import Init

@[expose] public section
/-!
Algebraic steps for Proposition 2.2 of the closing lemma manuscript.

The field identities hold over any characteristic-zero field. The estimates
use an ordered field. No conclusion about an implicit function, a global
oval or the generic rank of the angular response is assumed in these lemmas.
-/

namespace Starting.Quadrics
open Lean.Grind
variable {R : Type} [Field R] [IsCharP R 0]

/- Digit interpolation and simplicity. -/

def interp (C D : R) : R := -6669/1048576 + 165/4096*C + 155/512*D

def Center (C : R) : Prop := C = -13/32 ∨ C = -9/32 ∨ C = 3/32 ∨ C = 19/32

theorem centered_quartic (C D : R) (h : C^2 = D) :
    D^2 - interp C D = (C+13/32)*(C+9/32)*(C-3/32)*(C-19/32) := by
  subst D
  unfold interp
  grind

theorem center_iff (C D : R) (h : C^2 = D) :
    D^2 = interp C D ↔ Center C := by
  have f := centered_quartic C D h
  unfold Center
  constructor
  · intro he
    have z : (C+13/32)*(C+9/32)*(C-3/32)*(C-19/32) = 0 := by rw [← f, he]; grind
    rcases Field.of_mul_eq_zero z with z | z
    · rcases Field.of_mul_eq_zero z with z | z
      · rcases Field.of_mul_eq_zero z with z | z <;> grind
      · grind
    · grind
  · rintro (h'|h'|h'|h') <;> subst C <;> grind

theorem simple_center {C : R} (hc : Center C) :
    C ≠ 0 ∧ 1+C^2 ≠ 0 ∧ 4*C^3 - (155/256)*C - 165/4096 ≠ 0 := by
  rcases hc with h|h|h|h <;> subst C <;> grind

theorem binary {x : R} (h : x*x = x) : x = 0 ∨ x = 1 := by
  have hx : x * (x-1) = 0 := by grind
  rcases Field.of_mul_eq_zero hx with h|h <;> grind

inductive Kind where | left | middle | right

def typeX : Kind → R
  | .left => 0
  | .middle => 1
  | .right => 0

def typeY : Kind → R
  | .left => 0
  | .middle => 0
  | .right => 1

theorem classify {x y : R} (hx : x*x = x) (hy : y*y = y) (hxy : x*y = 0) :
    ∃ d : Kind, x = typeX d ∧ y = typeY d := by
  rcases binary hx with h|h <;> rcases binary hy with k|k <;> subst x <;> subst y
  · exact ⟨.left, rfl, rfl⟩
  · exact ⟨.right, rfl, rfl⟩
  · exact ⟨.middle, rfl, rfl⟩
  · grind

def r₁ : Kind → R
  | .left => 1
  | .middle => 102/203
  | .right => 0

def r₂ : Kind → R
  | .left => 0
  | .middle => 102/203
  | .right => 1

def q : Kind → R
  | .left => 1
  | _ => 102/101

def p : Kind → R
  | .right => 1
  | _ => 102/101

def πd : Kind → R
  | .left => -1/2
  | .middle => -8/33
  | .right => 0

def F₁ (a b : R) : R := a^2 + (101/102)*a*b
def F₂ (a b : R) : R := b^2 + (101/102)*a*b
def g (a b : R) : R := a + (17/16)*b
def w (d : Kind) (a b : R) : R := a + 2 * πd d * g a b

def M₁ (a b : R) : R := a + (102/101)*b
def M₂ (a b : R) : R := (102/101)*a + b

def X₀ (d : Kind) : R := typeX d / 8 + typeY d / 2
def Y₀ (d : Kind) : R := (1 + 3*typeX d + 7*typeY d)/8

theorem first_labels :
    X₀ .left = (0:R) ∧ Y₀ .left = (1/8:R) ∧
    X₀ .middle = (1/8:R) ∧ Y₀ .middle = (1/2:R) ∧
    X₀ .right = (1/2:R) ∧ Y₀ .right = (1:R) := by
  simp only [X₀, Y₀, typeX, typeY]
  grind

theorem first_linear_parts (a b : R) (hx : a/8 + b/2 = 0) (hy : (3*a+7*b)/8 = 0) :
    a = 0 ∧ b = 0 := by grind

theorem type_facts (d : Kind) :
    F₁ (r₁ d) (r₂ d) = (r₁ d : R) ∧ F₂ (r₁ d) (r₂ d) = (r₂ d : R) ∧
    M₁ (r₁ d) (r₂ d) = (q d : R) ∧ M₂ (r₁ d) (r₂ d) = (p d : R) ∧
    w d (r₁ d) (r₂ d) = (0:R) := by
  cases d <;> simp only [F₁, F₂, r₁, r₂, M₁, M₂, w, πd, g, p, q] <;> grind

/-- Columns of the inverse coordinate change are r_d and M⁻¹(0,1). -/
def A₁ (d : Kind) (C t H : R) := (C+t)*r₁ d + (10302/203)*H
def A₂ (d : Kind) (C t H : R) := (C+t)*r₂ d - (10201/203)*H

theorem second_labels (d : Kind) (C t H a b : R) :
    (a = A₁ d C t H ∧ b = A₂ d C t H) ↔
    (M₁ a b + 13/32*q d = q d * (13/32+C+t) ∧
     M₂ a b + 13/32*p d = p d * (13/32+C+t) + H) := by
  cases d <;> simp only [A₁, A₂, r₁, r₂, M₁, M₂, p, q] <;> grind


/- The two observations of the shifted quadratic row. -/

def B₁ (d : Kind) (C a b : R) := F₁ a b - 2*C*a + r₁ d * C^2
def B₂ (d : Kind) (C a b : R) := F₂ a b - 2*C*b + r₂ d * C^2

def α (d : Kind) : R := g (r₁ d) (r₂ d)

def δ : Kind → R
  | .left => 459045/110432
  | .middle => 10201/3248
  | .right => 6969/3248

def σ : Kind → R
  | .left => 1050703/19488
  | .middle => 346834/6699
  | .right => 10403/203

def μ : Kind → R
  | .left => -124735/110432
  | .middle => -6969/3248
  | .right => -10201/3248

def ν (_ : Kind) : R := 10201/203

def η : Kind → R
  | .left => 1030301/19488
  | .middle => 116756/2233
  | .right => 10201/203

def χ : Kind → R
  | .left => 0
  | .middle => 173417/6699
  | .right => 10201/203

def K (d : Kind) (C t H : R) := μ d * t + ν d * H + δ d * C

def J (d : Kind) (C τ t H : R) :=
  τ*(1+C^2)^2*(σ d*C-η d*t-χ d*H) - K d C t H*(2*α d*t^2 + H*K d C t H)

def reduced (d : Kind) (C τ a b : R) :=
  (g (B₁ d C a b) (B₂ d C a b))^2 +
     τ*(1+C^2)^2*w d (B₁ d C a b) (B₂ d C a b)

theorem parameter_signs [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R]
    [OrderedRing R] (d : Kind) : 0 < (α d : R) ∧ 0 < (σ d : R) ∧ 0 < (δ d : R) := by
  cases d <;> simp only [α, g, r₁, r₂, σ, δ] <;> grind

omit [IsCharP R 0] in
theorem J_origin (d : Kind) (C τ : R) :
    J d C τ 0 0 = τ*(1+C^2)^2*σ d*C := by
  unfold J
  grind

theorem J_origin_ne (d : Kind) {C τ : R} (hc : Center C) (hτ : τ ≠ 0) :
    J d C τ 0 0 ≠ 0 := by
  have hs : (σ d : R) ≠ 0 := by cases d <;> simp only [σ] <;> grind
  obtain ⟨hC, hψ, _⟩ := simple_center hc
  rw [J_origin]
  intro h
  have h₁ := (Field.of_mul_eq_zero h).resolve_right hC
  have h₂ := (Field.of_mul_eq_zero h₁).resolve_right hs
  have h₃ := (Field.of_mul_eq_zero h₂).resolve_left hτ
  exact hψ (Field.of_pow_eq_zero _ _ h₃)

theorem projected_g (d : Kind) (C t H : R) :
    g (B₁ d C (A₁ d C t H) (A₂ d C t H)) (B₂ d C (A₁ d C t H) (A₂ d C t H)) =
      α d*t^2 + H*K d C t H := by
  cases d <;> simp only [g, B₁, B₂, A₁, A₂, F₁, F₂, α, K, r₁, r₂, δ, μ, ν] <;> grind

theorem projected_w (d : Kind) (C t H : R) :
    w d (B₁ d C (A₁ d C t H) (A₂ d C t H)) (B₂ d C (A₁ d C t H) (A₂ d C t H)) =
      H*(η d*t + χ d*H - σ d*C) := by
  cases d <;> simp only [w, g, B₁, B₂, A₁, A₂, F₁, F₂, πd, r₁, r₂, σ, η, χ] <;> grind

/-- An exact fourth-order factorization, before any analytic estimates. -/
theorem quartic_factor (d : Kind) (C τ t H : R) :
    reduced d C τ (A₁ d C t H) (A₂ d C t H) =
      (α d)^2*t^4 - H*J d C τ t H := by
  unfold reduced
  rw [projected_g, projected_w]
  unfold J
  grind

theorem reduced_iff (d : Kind) (C τ t H : R) :
    reduced d C τ (A₁ d C t H) (A₂ d C t H) = 0 ↔
      H*J d C τ t H = (α d)^2*t^4 := by
  rw [quartic_factor]
  grind

theorem unique_contact (d : Kind) (C τ t : R) :
    reduced d C τ (A₁ d C t 0) (A₂ d C t 0) = 0 ↔ t = 0 := by
  have hα : (α d : R) ≠ 0 := by cases d <;> simp only [α, g, r₁, r₂] <;> grind
  rw [reduced_iff, Semiring.zero_mul]
  constructor
  · intro h
    rcases Field.of_mul_eq_zero h.symm with h|h
    · exact (hα (Field.of_pow_eq_zero _ _ h)).elim
    · exact Field.of_pow_eq_zero _ _ h
  · intro h
    subst t
    grind


/- The two shape equations after using C² = D, D² = interp C D, xy = 0. -/

def Shape (d : Kind) (C τ a b P : R) : Prop :=
  (1+C^2)*P = g (B₁ d C a b) (B₂ d C a b) + τ*πd d*(1+C^2)^2 ∧
  P^2 + τ*B₁ d C a b - τ^2*(πd d)^2*(1+C^2)^2 = 0

omit [IsCharP R 0] in
private theorem eliminate_square (ψ s b τ π P : R) (hp : ψ ≠ 0)
    (h : ψ*P = s+τ*π*ψ^2) :
    P^2 + τ*b - τ^2*π^2*ψ^2 = 0 ↔ s^2 + τ*ψ^2*(b+2*π*s) = 0 := by
  have he : ψ^2*(P^2 + τ*b - τ^2*π^2*ψ^2) = s^2 + τ*ψ^2*(b+2*π*s) := by
    calc
      _ = (ψ*P)^2 + ψ^2*(τ*b - τ^2*π^2*ψ^2) := by grind
      _ = _ := by rw [h]; grind
  rw [← he]
  constructor
  · intro h'
    rw [h', Semiring.mul_zero]
  · intro h'
    exact (Field.of_mul_eq_zero h').resolve_left (fun hn => hp (Field.of_pow_eq_zero _ _ hn))

theorem shape_iff {C : R} (hc : Center C) (d : Kind) (τ a b P : R) :
    Shape d C τ a b P ↔
      (1+C^2)*P = g (B₁ d C a b) (B₂ d C a b) + τ*πd d*(1+C^2)^2 ∧
      reduced d C τ a b = 0 := by
  unfold Shape reduced w
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨h1, (eliminate_square _ _ _ _ _ _ (simple_center hc).2.1 h1).mp h2⟩
  · rintro ⟨h1,h2⟩
    exact ⟨h1, (eliminate_square _ _ _ _ _ _ (simple_center hc).2.1 h1).mpr h2⟩

theorem shape_iff_contact {C : R} (hc : Center C) (d : Kind) (τ t H P : R) :
    Shape d C τ (A₁ d C t H) (A₂ d C t H) P ↔
    ((1+C^2)*P = α d*t^2 + H*K d C t H + τ*πd d*(1+C^2)^2 ∧
     H*J d C τ t H = (α d)^2*t^4) := by
  rw [shape_iff hc, projected_g, reduced_iff]

theorem sample {C : R} (hc : Center C) (d : Kind) (τ : R) :
    Shape d C τ (C*r₁ d) (C*r₂ d) (τ*πd d*(1+C^2)) := by
  have h₁ : C*r₁ d = A₁ d C 0 0 := by unfold A₁; grind
  have h₂ : C*r₂ d = A₂ d C 0 0 := by unfold A₂; grind
  rw [h₁, h₂, shape_iff_contact hc]
  grind

/- Limiting curve in rescaled coordinates t = ε T, H = ε² Y with ε² = τψ².
The scaled polynomial below is defined at ε=0 as well. -/

def scaled (d : Kind) (C ε T Y : R) : R :=
  (α d*T^2 + Y*K d C (ε*T) (ε^2*Y))^2 +
    Y*(η d*(ε*T) + χ d*(ε^2*Y) - σ d*C)

theorem rescale (d : Kind) (C τ ε T Y : R) (he : τ*(1+C^2)^2 = ε^2) :
    reduced d C τ (A₁ d C (ε*T) (ε^2*Y)) (A₂ d C (ε*T) (ε^2*Y)) =
      ε^4 * scaled d C ε T Y := by
  unfold reduced scaled
  rw [projected_g, projected_w, he]
  grind

def S (d : Kind) (C T Y : R) := α d*T^2 + δ d*C*Y

omit [IsCharP R 0] in
theorem limit_eq (d : Kind) (C T Y : R) :
    scaled d C 0 T Y = (S d C T Y)^2 - σ d*C*Y := by
  unfold scaled S K
  grind

omit [IsCharP R 0] in
theorem ellipse_identity (d : Kind) (C T Y : R) :
    4*(δ d)^2*scaled d C 0 T Y =
      (2*δ d*S d C T Y-σ d)^2 + 4*δ d*σ d*α d*T^2 - (σ d)^2 := by
  rw [limit_eq]
  unfold S
  grind

omit [IsCharP R 0] in
private theorem regular_aux (A B D C T Y s : R) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (h4 : (4:R) ≠ 0) (hs : s = A*T^2 + D*C*Y) (hf : s^2 - B*C*Y = 0)
    (hT : 4*A*T*s = 0) (hY : 2*D*C*s-B*C = 0) : False := by
  have h1 : 2*D*s = B := by
    have h₂ : (2*D*s-B)*C = 0 := by grind
    have := (Field.of_mul_eq_zero h₂).resolve_right hC
    grind
  have sn : s ≠ 0 := by intro h; rw [h] at h1; grind
  have tz := (Field.of_mul_eq_zero ((Field.of_mul_eq_zero hT).resolve_right sn)).resolve_left
    (fun h => hA ((Field.of_mul_eq_zero h).resolve_left h4))
  have hs' : s = D*C*Y := by rw [tz] at hs; grind
  have hsq : s^2 = 0 := by
    rw [← h1] at hf
    grind
  exact sn (Field.of_pow_eq_zero _ _ hsq)

/-- The two first partial derivatives of the limiting polynomial cannot both vanish. -/
theorem limit_regular (d : Kind) {C T Y : R} (hc : Center C) (hf : scaled d C 0 T Y = 0) :
    ¬ (4*α d*T*S d C T Y = 0 ∧ 2*δ d*C*S d C T Y - σ d*C = 0) := by
  have hα : (α d : R) ≠ 0 := by cases d <;> simp only [α, g, r₁, r₂] <;> grind
  have hσ : (σ d : R) ≠ 0 := by cases d <;> simp only [σ] <;> grind
  rw [limit_eq] at hf
  rintro ⟨hT, hY⟩
  exact regular_aux _ _ _ _ _ _ _ hα hσ (simple_center hc).1 (by grind) rfl hf hT hY


/- An explicit lower bound for the positive definite combination. -/

def e₁ : Kind → R
  | .left => 1
  | .middle => 33/32
  | .right => 1717/1648

def e₂ : Kind → R
  | .left => 101/103
  | .middle => 33/32
  | .right => 17/16

def form (x y a b : R) := x*F₁ a b + y*F₂ a b

private def coeff : Kind → R
  | .left => 135/1751
  | .middle => 33/544
  | .right => 69/1648

private theorem coeff_eq (d : Kind) : δ d/σ d = (coeff d : R) := by
  have hd : δ d = (coeff d : R)*σ d := by cases d <;> simp only [coeff, δ, σ] <;> grind
  have hn : (σ d : R) ≠ 0 := by cases d <;> simp only [σ] <;> grind
  rw [hd, Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel hn, Semiring.mul_one]

private theorem eta_eq (d : Kind) (a b : R) :
    g a b + δ d/σ d*w d a b = e₁ d*a + e₂ d*b := by
  rw [coeff_eq]
  cases d <;> simp only [g, w, coeff, e₁, e₂, πd] <;> grind

theorem combined_projection (d : Kind) (C a b : R) :
    g (B₁ d C a b) (B₂ d C a b) + δ d/σ d*w d (B₁ d C a b) (B₂ d C a b) =
      form (e₁ d) (e₂ d) (a-C*r₁ d) (b-C*r₂ d) := by
  rw [eta_eq]
  cases d <;> simp only [B₁, B₂, form, F₁, F₂, r₁, r₂, e₁, e₂] <;> grind

section Ordered
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

private theorem form_bound (x y a b : R) (ha : 0 < x-1/256)
    (hd : 0 < 4*(x-1/256)*(y-1/256)-((101/102)*(x+y))^2) :
    (a^2+b^2)/256 ≤ form x y a b := by
  let A := x-1/256
  let B := y-1/256
  let E := (101/102)*(x+y)
  have hp : 0 < 4*A := OrderedRing.mul_pos (by grind) ha
  have hb : 0 ≤ (4*A*B-E^2)*b^2 :=
    OrderedRing.mul_nonneg (Std.le_of_lt hd) OrderedRing.sq_nonneg
  have h₁ : 0 ≤ (2*A*a+E*b)^2 := OrderedRing.sq_nonneg
  have he : 4*A*(form x y a b - (a^2+b^2)/256) =
       (2*A*a+E*b)^2 + (4*A*B-E^2)*b^2 := by
    unfold form F₁ F₂ A B E
    grind
  apply Classical.byContradiction
  intro h
  have hn : form x y a b - (a^2+b^2)/256 < 0 := by grind
  have ht := OrderedRing.mul_neg_of_pos_of_neg hp hn
  rw [he] at ht
  grind

theorem g_bound (a b : R) : (a^2+b^2)/256 ≤ g (F₁ a b) (F₂ a b) := by
  have h := form_bound 1 (17/16) a b (by grind) (by grind)
  unfold form at h
  rw [Semiring.one_mul] at h
  exact h

theorem combined_bound (d : Kind) (C a b : R) :
    ((a-C*r₁ d)^2 + (b-C*r₂ d)^2)/256 ≤
      g (B₁ d C a b) (B₂ d C a b) + δ d/σ d*w d (B₁ d C a b) (B₂ d C a b) := by
  rw [combined_projection]
  apply form_bound <;> cases d <;> simp only [e₁, e₂] <;> grind

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
private theorem cancel_ratio {U D L s v : R} (hu : U ≠ 0)
    (h : s^2+U*v = 0) : s + L/D*v = s - L*s^2/(D*U) := by
  have he : s^2 = -(U*v) := by grind
  rw [he, Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.inv_mul]
  have := Field.mul_inv_cancel hu
  grind

theorem concentration (d : Kind) {C τ a b : R} (hc : Center C) (hτ : τ ≠ 0)
    (hr : reduced d C τ a b = 0) :
    let s := g (B₁ d C a b) (B₂ d C a b)
    ((a-C*r₁ d)^2 + (b-C*r₂ d)^2)/256 ≤ s - δ d*s^2/(σ d*(τ*(1+C^2)^2)) := by
  have hu : τ*(1+C^2)^2 ≠ 0 := by
    intro h
    have h' := (Field.of_mul_eq_zero h).resolve_left hτ
    exact (simple_center hc).2.1 (Field.of_pow_eq_zero _ _ h')
  unfold reduced at hr
  have he := cancel_ratio (D := σ d) (L := δ d) hu hr
  dsimp only
  rw [← he]
  exact combined_bound d C a b

/-- Conversion from a relative clock bound to the ratio in part 1. -/
theorem clock_bound (h u v : R)
    (lo : -(h^2 + (u^2+v^2)) ≤ 21*((u^2+v^2) - h^2))
    (hi : 21*((u^2+v^2) - h^2) ≤ h^2 + (u^2+v^2)) :
    -(h^2)/10 ≤ (u^2+v^2)-h^2 ∧ (u^2+v^2)-h^2 ≤ h^2/10 := by
  have hn : 0 ≤ h^2 := OrderedRing.sq_nonneg
  grind

end Ordered


/- Quadratic recovery on the slice h=1. For now the shear coefficient λ
may be arbitrary. It equals 1/2 in the specified construction. -/

def Xi (u v Z TC TD : R) : R := u*Z-v*(TC+TD)

def Nine (shear u v x y X Y a b Z TC TD Ta Tb : R) : Prop :=
  x*x=x ∧ y*y=y ∧ Z=u*x+v*(X+Y) ∧
  TC=u*X+shear*Xi u v Z TC TD ∧ TD=u*Y-shear*Xi u v Z TC TD ∧
  Ta=u*a ∧ Tb=u*b ∧
  X^2 + 2*shear*x*TC - shear^2*Xi u v Z TC TD = Y-shear*u*x ∧
  Y^2 - 2*shear*x*TD - shear^2*Xi u v Z TC TD = interp (X+shear*u*x) (Y-shear*u*x)

omit [IsCharP R 0] in
private theorem solve_three (shear u v x C D Z TC TD : R)
    (hz : Z = u*x+v*(C-shear*u*x+(D+shear*u*x)))
    (hc : TC=u*(C-shear*u*x)+shear*Xi u v Z TC TD)
    (hd : TD=u*(D+shear*u*x)-shear*Xi u v Z TC TD) :
    Z=u*x+v*(C+D) ∧ TC=u*C ∧ TD=u*D := by
  have ht : TC+TD=u*(C+D) := by rw [hc, hd]; grind
  have hxi : Xi u v Z TC TD = u^2*x := by
    unfold Xi
    rw [ht,hz]
    grind
  rw [hxi] at hc hd
  exact ⟨by rw [hz]; grind, by rw [hc]; grind, by rw [hd]; grind⟩

/-- Exact equivalence. In particular no unit-clock assumption is needed here. -/
theorem nine_iff (shear u v x y C D a b Z TC TD Ta Tb : R) :
    Nine shear u v x y (C-shear*u*x) (D+shear*u*x) a b Z TC TD Ta Tb ↔
    x*x=x ∧ y*y=y ∧ C^2=D ∧ Center C ∧
      Z=u*x+v*(C+D) ∧ TC=u*C ∧ TD=u*D ∧ Ta=u*a ∧ Tb=u*b := by
  have hxi : Xi u v (u*x+v*(C+D)) (u*C) (u*D) = u^2*x := by unfold Xi; grind
  have hC : C-shear*u*x+shear*u*x=C := by grind
  have hD : D+shear*u*x-shear*u*x=D := by grind
  have h₁ (hx : x*x=x) :
      (C-shear*u*x)^2 + 2*shear*x*(u*C) - shear^2*(u^2*x) = C^2 := by grind
  have h₂ (hx : x*x=x) :
      (D+shear*u*x)^2 - 2*shear*x*(u*D) - shear^2*(u^2*x) = D^2 := by grind
  constructor
  · rintro ⟨hx,hy,hz,hc,hd,ha,hb,hc',hd'⟩
    obtain ⟨hz',hc'',hd''⟩ := solve_three _ _ _ _ _ _ _ _ _ hz hc hd
    clear hz hc hd
    subst Z TC TD
    rw [hxi, h₁ hx, hD] at hc'
    rw [hxi, h₂ hx, hC, hD] at hd'
    exact ⟨hx, hy, hc', (center_iff C D hc').mp hd', rfl, rfl, rfl, ha, hb⟩
  · rintro ⟨hx,hy,hc,he,hz,htc,htd,ha,hb⟩
    subst Z TC TD
    unfold Nine
    rw [hxi, h₁ hx, h₂ hx, hC, hD]
    exact ⟨hx, hy, by grind, by grind, by grind, ha, hb, hc, (center_iff C D hc).mpr he⟩

/-- The auxiliary quadrics that are added to control the system at infinity. -/
def Ustar (u v Z X Y TC TD : R) := v*Z-(X+Y)+u*(TC+TD)
def Vstar (shear u v Z X Y TC TD : R) := v*Y-shear*Ustar u v Z X Y TC TD
def Wstar (u v x Z V : R) := -6669/1048576*v + 165/4096*(Z-u*x-V) + 155/512*V
def rhsH (shear u v x X Y Z TC TD : R) :=
  let V := Vstar shear u v Z X Y TC TD
  x*(TC-TD)-2*shear*Xi u v Z TC TD + V + Z*(Y-X) - Wstar u v x Z V

theorem aux_lift (shear u v x C D : R) (hx : x*x=x) (hc : C^2=D)
    (he : Center C) (hu : u^2+v^2=1) :
    let Z := u*x+v*(C+D)
    let X := C-shear*u*x
    let Y := D+shear*u*x
    (u*C)^2=u*(u*D) ∧
    (u*D)^2 = -6669/1048576*u^2 + 165/4096*u*(u*C) + 155/512*u*(u*D) ∧
    shear*(Z^2-Xi u v Z (u*C) (u*D)-(X+Y)^2+(u*C+u*D)^2) =
      rhsH shear u v x X Y Z (u*C) (u*D) := by
  have hd := (center_iff C D hc).mpr he
  have hξ : Xi u v (u*x+v*(C+D)) (u*C) (u*D) = u^2*x := by unfold Xi; grind
  have hU : Ustar u v (u*x+v*(C+D)) (C-shear*u*x) (D+shear*u*x) (u*C) (u*D) = v*u*x := by
    unfold Ustar
    grind
  have hV : Vstar shear u v (u*x+v*(C+D)) (C-shear*u*x) (D+shear*u*x) (u*C) (u*D) = v*D := by
    unfold Vstar
    rw [hU]
    grind
  have hW : Wstar u v x (u*x+v*(C+D)) (v*D) = v*D^2 := by
    unfold Wstar
    rw [hd]
    unfold interp
    grind
  dsimp only
  refine ⟨by grind, ?_, ?_⟩
  · calc
      (u*D)^2 = u^2*D^2 := by grind
      _ = _ := by rw [hd]; unfold interp; grind
  · unfold rhsH
    dsimp only
    rw [hξ, hV, hW]
    grind


/- Homogeneous linear system in the nine recovered columns of the Jacobian.
The clocks and the four remaining coordinates are fixed. -/

omit [IsCharP R 0] in
private theorem binary_tangent {x dx : R} (hx : x*x=x) (hdx : 2*x*dx = dx) :
    dx = 0 := by
  have hz : x*(x-1) = 0 := by grind
  rcases Field.of_mul_eq_zero hz with hz|hz <;> grind

private theorem digit_tangent {C dX dY : R} (hc : Center C)
    (hX : 2*C*dX=dY) (hY : 2*C^2*dY = 165/4096*dX + 155/512*dY) :
    dX = 0 ∧ dY = 0 := by
  have h : (4*C^3 - 155/256*C - 165/4096)*dX = 0 := by rw [← hX] at hY; grind
  have h₀ := (Field.of_mul_eq_zero h).resolve_left (simple_center hc).2.2
  exact ⟨h₀, by rw [← hX, h₀, Semiring.mul_zero]⟩

theorem nine_kernel (shear u v x y C dX dY dx dy dZ dTC dTD dTa dTb : R)
    (hx : x*x=x) (hy : y*y=y) (hc : Center C)
    (h₁ : 2*x*dx=dx) (h₂ : 2*y*dy=dy)
    (h₃ : dZ = u*dx + v*(dX+dY))
    (h₄ : dTC = u*dX + shear*Xi u v dZ dTC dTD)
    (h₅ : dTD = u*dY - shear*Xi u v dZ dTC dTD)
    (h₆ : dTa = 0) (h₇ : dTb = 0)
    (h₈ : 2*(C-shear*u*x)*dX + 2*shear*(dx*(u*C)+x*dTC) -
        shear^2*Xi u v dZ dTC dTD = dY - shear*u*dx)
    (h₉ : 2*(C^2+shear*u*x)*dY - 2*shear*(dx*(u*C^2)+x*dTD) -
        shear^2*Xi u v dZ dTC dTD = 165/4096*(dX+shear*u*dx) + 155/512*(dY-shear*u*dx)) :
    dx=0 ∧ dy=0 ∧ dZ=0 ∧ dTC=0 ∧ dTD=0 ∧ dTa=0 ∧ dTb=0 ∧ dX=0 ∧ dY=0 := by
  have dx₀ := binary_tangent hx h₁
  have dy₀ := binary_tangent hy h₂
  have sum : dTC + dTD = u*(dX+dY) := by rw [h₄, h₅]; grind
  have xi₀ : Xi u v dZ dTC dTD = 0 := by unfold Xi; rw [sum, h₃, dx₀]; grind
  rw [xi₀] at h₄ h₅ h₈ h₉
  rw [h₄, dx₀] at h₈
  rw [h₅, dx₀] at h₉
  have hX : 2*C*dX=dY := by grind
  have hY : 2*C^2*dY=165/4096*dX+155/512*dY := by grind
  obtain ⟨dX₀,dY₀⟩ := digit_tangent hc hX hY
  refine ⟨dx₀,dy₀,?_,?_,?_,h₆,h₇,dX₀,dY₀⟩ <;> grind

/- The slope factor in the two-row elimination. Its coefficients come
from the y coefficient of G₁, where π₂ - π₀ = 1/2 and g₂ - g₁ = 1/16.
The shear δ in the lift has now been fixed to 1/2.
-/

def m₁ (τ : R) : R := 1/16 + τ/2*(2 + 155/512 - 165/4096)
def n₁ (C τ : R) : R := m₁ τ - τ/2*(1 - 6669/1048576 + 165/4096*(C+C^2))
def slope (C τ u x ρ : R) := n₁ C τ + (1/2)*x*u*m₁ τ - ρ*u*(1+C^2+(1/2)*x*u)

theorem y_coefficient (τ C D : R) :
    (g (r₁ .right) (r₂ .right) - g (r₁ .left) (r₂ .left))*D +
    τ*(πd .right - πd .left)*(1 + 2*D + interp C D) =
    τ/2*(1 - 6669/1048576) + τ/2*(165/4096)*C + (m₁ τ + τ/2*(165/4096))*D := by
  simp only [g, r₁, r₂, πd, interp, m₁]
  grind

section SlopeOrder
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

omit [IsCharP R 0] in
private theorem unit_clock {u v : R} (h : u^2+v^2=1) : -1 ≤ u ∧ u ≤ 1 := by
  have h1 : 0 ≤ (u-1)^2 := OrderedRing.sq_nonneg
  have h2 : 0 ≤ (u+1)^2 := OrderedRing.sq_nonneg
  have h3 : 0 ≤ v^2 := OrderedRing.sq_nonneg
  grind

/-- The manuscript only asks for a nonvanishing slope at small parameters. -/
theorem slope_control {C τ u v x ρ : R} (hc : Center C) (ht : 0 ≤ τ)
    (hu : u^2+v^2=1) (hx : x*x=x) (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128) :
    1/64 ≤ slope C τ u x ρ := by
  obtain ⟨hlo,hhi⟩ := unit_clock hu
  have hx' : -1 ≤ x*u ∧ x*u ≤ 1 := by rcases binary hx with h|h <;> subst x <;> grind
  let E := 1 + (1/2)*x*u
  let B := 1 - 6669/1048576 + (165/4096)*(C+C^2)
  let L := (2 + 155/512 - 165/4096 : R)
  have he : 1/2 ≤ E ∧ E ≤ 3/2 := by unfold E; grind
  have hd : 0 ≤ C^2 ∧ C^2 ≤ 1/2 ∧ B ≤ 17/16 := by
    unfold B
    rcases hc with h|h|h|h <;> subst C <;> grind
  have hEl : 0 ≤ E*L-B := by unfold L; grind
  have hprod := OrderedRing.mul_nonneg ht hEl
  have hne : 0 ≤ E+C^2 := by grind
  have hupper : ρ*u*(E+C^2) ≤ 1/64 := by
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hhi hρ
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 hne
    have h3 := OrderedRing.mul_le_mul_of_nonneg_right hsmall hne
    grind
  have eq : slope C τ u x ρ = E/16 + τ*(E*L-B)/2 - ρ*u*(E+C^2) := by
    unfold slope n₁ m₁ E L B
    grind
  rw [eq]
  grind

omit [IsCharP R 0] in
theorem final_multiplier {c u : R} (hc : 0 ≤ c) : 1 + c*u^2 ≠ 0 := by
  have hn := OrderedRing.mul_nonneg hc (OrderedRing.sq_nonneg (a := u))
  grind

end SlopeOrder


/- Quadratic representatives L₁, L₂, K₁, K₂.
Use h=1. The variables a,b are the two A entries, ρ is the small shear
called ν in the lift, and j is the independent residual T_P-uP.
Rows k₁,k₂ below represent ρK₁,ρK₂ to avoid division by ρ. -/

structure Triple (R : Type) where
  a : R
  b : R
  c : R

structure Table (R : Type) where
  base : Triple R
  xt : Triple R
  yt : Triple R

def Triple.eval (f : Triple R) (C D : R) := f.a + f.b*C + f.c*D

def Triple.diff (p₁ p₂ : Triple R) : Triple R := ⟨p₁.a-p₂.a,p₁.b-p₂.b,p₁.c-p₂.c⟩

def Table.eval (f : Table R) (x y C D : R) :=
  f.base.eval C D + x*f.xt.eval C D + y*f.yt.eval C D

def Table.m (f : Table R) := f.yt.c - f.yt.b
def Table.n (f : Table R) (C D : R) := f.m - f.yt.a - f.yt.b*(C+D)

def onTypes (f : Kind → Triple R) : Table R :=
  ⟨f .left, (f .middle).diff (f .left), (f .right).diff (f .left)⟩

def digitRow (s t : R) : Triple R :=
  ⟨t*(1-6669/1048576), t*(165/4096), s+t*(2+155/512)⟩

def tab₁ (τ : R) := onTypes fun d => digitRow (g (r₁ d) (r₂ d)) (τ*πd d)
def tab₂ (τ : R) := onTypes fun d => digitRow (τ*r₁ d) (-τ^2*(πd d)^2)

omit [IsCharP R 0] in
theorem type_interp (d : Kind) (f : Kind → Triple R) (C D : R) :
    (onTypes f).eval (typeX d) (typeY d) C D = (f d).eval C D := by
  cases d <;> simp only [onTypes, Table.eval, Triple.diff, Triple.eval, typeX, typeY] <;> grind

theorem digit_eval (s t : R) {C : R} (hc : Center C) :
    (digitRow s t).eval C (C^2) = s*C^2 + t*(1+C^2)^2 := by
  have hi := (center_iff C (C^2) rfl).mpr hc
  simp only [digitRow, Triple.eval]
  unfold interp at hi
  grind

theorem table_one (C τ : R) :
    (tab₁ τ).m = m₁ τ ∧ (tab₁ τ).n C (C^2) = n₁ C τ := by
  simp only [Table.n, Table.m, tab₁, onTypes, Triple.diff, digitRow, g, r₁, r₂, πd, m₁, n₁]
  grind

def G₁ (f : Table R) (x y C D a b P : R) :=
  g (F₁ a b) (F₂ a b) - 2*C*g a b + f.eval x y C D - (1+D)*P

def G₂ (f : Table R) (τ x y C D a b P : R) :=
  P^2 + τ*(F₁ a b - 2*C*a) + f.eval x y C D

theorem shape_from_rows (d : Kind) {C : R} (hc : Center C) (τ a b P : R) :
    (G₁ (tab₁ τ) (typeX d) (typeY d) C (C^2) a b P = 0 ∧
     G₂ (tab₂ τ) τ (typeX d) (typeY d) C (C^2) a b P = 0) ↔ Shape d C τ a b P := by
  unfold G₁ G₂ tab₁ tab₂
  rw [type_interp, type_interp, digit_eval _ _ hc, digit_eval _ _ hc]
  unfold Shape B₁ B₂ g
  apply and_congr <;> grind

structure Lift (R : Type) where
  u : R
  v : R
  x : R
  y : R
  X : R
  Y : R
  a : R
  b : R
  R₀ : R
  Z : R
  TC : R
  TD : R
  Ta : R
  Tb : R
  TP : R

def lift (ρ u v x y C D a b P j : R) : Lift R :=
  ⟨u,v,x,y,C-(1/2)*u*x,D+(1/2)*u*x,a,b,P+ρ*u*y,u*x+v*(C+D),u*C,u*D,u*a,u*b,u*P+j⟩

namespace Lift

def C (l : Lift R) := l.X + (1/2)*l.u*l.x
def D (l : Lift R) := l.Y - (1/2)*l.u*l.x
def P (l : Lift R) (ρ : R) := l.R₀ - ρ*l.u*l.y

def affine (l : Lift R) (f : Table R) :=
  f.base.eval l.C l.D + l.x*f.xt.eval l.X l.Y + l.y*f.yt.eval l.X l.Y +
    (f.xt.b-f.xt.c)*(1/2)*l.u*l.x

def L₁ (l : Lift R) (ρ : R) (f : Table R) :=
  g (F₁ l.a l.b) (F₂ l.a l.b) - 2*(l.X*g l.a l.b + (1/2)*l.x*g l.Ta l.Tb) +
    l.affine f - l.P ρ - (l.Y*l.R₀-(1/2)*l.x*l.TP-ρ*l.y*l.TD)

def L₂ (l : Lift R) (ρ τ : R) (f : Table R) :=
  l.R₀^2 - 2*ρ*l.y*l.TP - ρ*(l.u*l.R₀-l.TP) +
    τ*(F₁ l.a l.b - 2*(l.X*l.a + (1/2)*l.x*l.Ta)) + l.affine f

def lin (l : Lift R) (f : Triple R) := f.a*l.u + f.b*l.TC + f.c*l.TD

def uG (l : Lift R) (f : Table R) :=
  g (l.a*l.Ta + 101/204*(l.a*l.Tb+l.b*l.Ta)) (l.b*l.Tb + 101/204*(l.a*l.Tb+l.b*l.Ta)) -
  2*l.TC*g l.a l.b + l.lin f.base + l.x*l.lin f.xt + l.y*l.lin f.yt - l.TP - l.Y*l.TP

def weighted (l : Lift R) (ρ : R) (f : Table R) :=
  let u₂x := Xi l.u l.v l.Z l.TC l.TD
  let u₂xC := 2*(l.TD-l.X*l.TC)
  let u₂xD := 2*(l.Y*l.TC-l.X*l.TD)-u₂xC
  ρ*(l.u*l.lin f.base + f.xt.a*u₂x + f.xt.b*u₂xC + f.xt.c*u₂xD) +
    f.yt.a*(l.u*l.R₀-l.TP) + f.yt.b*(l.R₀*l.TC-l.X*l.TP) + f.yt.c*(l.R₀*l.TD-l.Y*l.TP)

def k₁ (l : Lift R) (ρ : R) (f : Table R) :=
  ρ*(g (F₁ l.Ta l.Tb) (F₂ l.Ta l.Tb) - 2*l.TC*g l.Ta l.Tb - (l.u+l.TD)*l.TP) +
    l.weighted ρ f - f.m*l.uG f

def k₂ (l : Lift R) (ρ τ : R) (f₁ f₂ : Table R) :=
  ρ*(l.TP^2 + τ*(F₁ l.Ta l.Tb - 2*l.TC*l.Ta)) + l.weighted ρ f₂ - f₂.m*l.uG f₁

end Lift

theorem affine_identity (ρ u v x y C D a b P j : R) (hx : x*x = x) (f : Table R) :
    (lift ρ u v x y C D a b P j).affine f = f.eval x y C D + (1/2)*u*f.m*x*y := by
  simp only [lift, Lift.affine, Lift.C, Lift.D, Table.eval, Triple.eval, Table.m]
  grind

theorem L₁_identity (ρ u v x y C D a b P j : R) (hx : x*x=x) (f : Table R) :
    (lift ρ u v x y C D a b P j).L₁ ρ f =
      G₁ f x y C D a b P + (1/2)*x*j + (1/2)*u*(f.m-ρ*u)*x*y := by
  unfold Lift.L₁
  rw [affine_identity _ _ _ _ _ _ _ _ _ _ _ hx]
  simp only [G₁, lift, g, Lift.P]
  grind

theorem L₂_identity (ρ τ u v x y C D a b P j : R) (hx : x*x=x) (hy : y*y=y) (f : Table R) :
    (lift ρ u v x y C D a b P j).L₂ ρ τ f =
      G₂ f τ x y C D a b P + ρ*(1-2*y)*j + (1/2)*u*f.m*x*y := by
  unfold Lift.L₂
  rw [affine_identity _ _ _ _ _ _ _ _ _ _ _ hx]
  simp only [G₂, lift]
  grind


theorem combined_identity (ρ u v x y C a b P j : R) (f₁ f : Table R) :
    let l := lift ρ u v x y C (C^2) a b P j
    l.weighted ρ f - f.m*l.uG f₁ =
      ρ*u^2*f.eval x y C (C^2) - f.m*u*G₁ f₁ x y C (C^2) a b P + f.n C (C^2)*j := by
  simp only [G₁, Lift.weighted, Xi, Lift.uG, Lift.lin, lift, Table.eval, Table.n, Table.m,
    Triple.eval, g, F₁, F₂]
  grind

theorem k₁_identity (ρ u v x y C a b P j : R) (f : Table R) :
    (lift ρ u v x y C (C^2) a b P j).k₁ ρ f =
      (ρ*u^2-f.m*u)*G₁ f x y C (C^2) a b P + (f.n C (C^2)-ρ*u*(1+C^2))*j := by
  unfold Lift.k₁
  rw [show ∀ l m n : R, l+m-n=l+(m-n) from by intros; grind]
  have he := combined_identity ρ u v x y C a b P j f f
  dsimp only at he
  rw [he]
  simp only [G₁, lift, F₁, F₂, g]
  grind

theorem k₂_identity (ρ τ u v x y C a b P j : R) (f₁ f₂ : Table R) :
    (lift ρ u v x y C (C^2) a b P j).k₂ ρ τ f₁ f₂ =
      ρ*u^2*G₂ f₂ τ x y C (C^2) a b P - f₂.m*u*G₁ f₁ x y C (C^2) a b P +
      (f₂.n C (C^2)+2*ρ*u*P)*j + ρ*j^2 := by
  unfold Lift.k₂
  rw [show ∀ l m n : R, l+m-n=l+(m-n) from by intros; grind]
  have he := combined_identity ρ u v x y C a b P j f₁ f₂
  dsimp only at he
  rw [he]
  simp only [G₂, lift, F₁]
  grind

theorem slope_identity (ρ τ u v x y C a b P j : R) (hx : x*x=x) :
    let l := lift ρ u v x y C (C^2) a b P j
    l.k₁ ρ (tab₁ τ) - (ρ*u^2-m₁ τ*u)*l.L₁ ρ (tab₁ τ) =
      slope C τ u x ρ*j + (1/2)*u^2*(m₁ τ-ρ*u)^2*x*y := by
  dsimp only
  rw [k₁_identity, L₁_identity _ _ _ _ _ _ _ _ _ _ _ hx, (table_one C τ).1, (table_one C τ).2]
  unfold slope
  grind

/-- The last three lifted equations. The auxiliary J₀ term vanishes
by aux_lift on the unit circle. The third row is multiplied by ρ. -/
def LastThree (l : Lift R) (ρ τ c N : R) : Prop :=
  l.L₁ ρ (tab₁ τ) = 0 ∧ l.k₁ ρ (tab₁ τ) = 0 ∧
  ρ*(l.L₂ ρ τ (tab₂ τ)+N*l.x*l.y) + c*l.k₂ ρ τ (tab₁ τ) (tab₂ τ) = 0

private theorem final_rows (ρ τ c N u v x y C a b P j : R)
    (hx : x*x=x) (hy : y*y=y) (hxy : x*y=0)
    (hn : slope C τ u x ρ ≠ 0) (hρ : ρ ≠ 0) (hp : 1+c*u^2 ≠ 0) :
    LastThree (lift ρ u v x y C (C^2) a b P j) ρ τ c N ↔
      j=0 ∧ G₁ (tab₁ τ) x y C (C^2) a b P = 0 ∧ G₂ (tab₂ τ) τ x y C (C^2) a b P = 0 := by
  have hj (h : LastThree (lift ρ u v x y C (C^2) a b P j) ρ τ c N) : j=0 := by
    have he := slope_identity ρ τ u v x y C a b P j hx
    dsimp only at he
    rw [h.1, h.2.1, Semiring.mul_assoc _ x y, hxy] at he
    exact (Field.of_mul_eq_zero (show slope C τ u x ρ * j = 0 from by grind)).resolve_left hn
  have he₁ : (lift ρ u v x y C (C^2) a b P 0).L₁ ρ (tab₁ τ) =
      G₁ (tab₁ τ) x y C (C^2) a b P := by
    rw [L₁_identity _ _ _ _ _ _ _ _ _ _ _ hx, Semiring.mul_assoc _ x y, hxy]
    grind
  have he₂ (hg : G₁ (tab₁ τ) x y C (C^2) a b P = 0) :
      let l := lift ρ u v x y C (C^2) a b P 0
      ρ*(l.L₂ ρ τ (tab₂ τ) + N*l.x*l.y) + c*l.k₂ ρ τ (tab₁ τ) (tab₂ τ) =
        ρ*(1+c*u^2)*G₂ (tab₂ τ) τ x y C (C^2) a b P := by
    dsimp only
    rw [L₂_identity _ _ _ _ _ _ _ _ _ _ _ _ hx hy, k₂_identity, hg]
    simp only [lift]
    grind
  constructor
  · intro h
    have h₀ := hj h
    subst j
    have hg := he₁.symm.trans h.1
    have hm := (he₂ hg).symm.trans h.2.2
    exact ⟨rfl, hg, (Field.of_mul_eq_zero hm).resolve_left
      (fun hz => hp ((Field.of_mul_eq_zero hz).resolve_left hρ))⟩
  · rintro ⟨rfl, hg, hg₂⟩
    refine ⟨he₁.trans hg, ?_, (he₂ hg).trans ?_⟩
    · rw [k₁_identity, hg]
      grind
    · rw [hg₂, Semiring.mul_zero]

theorem lift_iff_shape [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (d : Kind) (ρ τ c N u v C a b P j : R) (hc : Center C)
    (hu : u^2+v^2=1) (hτ : 0 ≤ τ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/128) (hs : 0 ≤ c) :
    LastThree (lift ρ u v (typeX d) (typeY d) C (C^2) a b P j) ρ τ c N ↔
      j=0 ∧ Shape d C τ a b P := by
  have hx : (typeX d : R)*typeX d=typeX d := by cases d <;> simp only [typeX] <;> grind
  have hy : (typeY d : R)*typeY d=typeY d := by cases d <;> simp only [typeY] <;> grind
  have hxy : (typeX d : R)*typeY d=0 := by cases d <;> simp only [typeX,typeY] <;> grind
  have hb := slope_control hc hτ hu hx (Std.le_of_lt hρ) hρ'
  have hn : slope C τ u (typeX d) ρ ≠ 0 := by grind
  rw [final_rows _ _ _ _ _ _ _ _ _ _ _ _ _ hx hy hxy hn (by grind) (final_multiplier hs),
      shape_from_rows d hc]


/- The twelve equations of the initial construction, on h=1. -/

def Lift.recover (l : Lift R) : Prop :=
  Nine (1/2) l.u l.v l.x l.y l.X l.Y l.a l.b l.Z l.TC l.TD l.Ta l.Tb

def Lift.J₀ (l : Lift R) : R :=
  (l.TC^2 - l.u*l.TD) +
  (l.TD^2 - (-6669/1048576*l.u^2 + 165/4096*l.u*l.TC + 155/512*l.u*l.TD)) +
  (l.Z^2 - Xi l.u l.v l.Z l.TC l.TD - (l.X+l.Y)^2 + (l.TC+l.TD)^2 -
    2*rhsH (1/2) l.u l.v l.x l.X l.Y l.Z l.TC l.TD)

def Twelve (ρ τ c N : R) (l : Lift R) : Prop :=
  l.recover ∧ l.L₁ ρ (tab₁ τ) = 0 ∧ l.k₁ ρ (tab₁ τ) = 0 ∧
    ρ*(l.L₂ ρ τ (tab₂ τ) + N*l.x*l.y + l.J₀) + c*l.k₂ ρ τ (tab₁ τ) (tab₂ τ) = 0

theorem lift_recover {C x y : R} (hx : x*x=x) (hy : y*y=y) (hc : Center C)
    (ρ u v a b P j : R) :
    (lift ρ u v x y C (C^2) a b P j).recover := by
  exact (nine_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hx,hy,rfl,hc,rfl,rfl,rfl,rfl,rfl⟩

theorem recover_lift (l : Lift R) (ρ : R) (hl : l.recover) :
    l.x*l.x = l.x ∧ l.y*l.y = l.y ∧ Center l.C ∧
    l = lift ρ l.u l.v l.x l.y l.C (l.C^2) l.a l.b (l.P ρ) (l.TP-l.u*l.P ρ) := by
  have hx : l.C-1/2*l.u*l.x=l.X := by unfold Lift.C; grind
  have hy : l.D+1/2*l.u*l.x=l.Y := by unfold Lift.D; grind
  have ht := nine_iff (1/2) l.u l.v l.x l.y l.C l.D l.a l.b l.Z l.TC l.TD l.Ta l.Tb
  rw [hx,hy] at ht
  obtain ⟨h1,h2,hd,he,hz,hc,hd',ha,hb⟩ := ht.mp hl
  refine ⟨h1,h2,he,?_⟩
  unfold lift
  rw [hd,hx,hy,← hz,← hc,← hd',← ha,← hb]
  have hp : l.P ρ+ρ*l.u*l.y=l.R₀ := by unfold Lift.P; grind
  have htp : l.u*l.P ρ+(l.TP-l.u*l.P ρ)=l.TP := by grind
  rw [hp,htp]

theorem aux_zero {C u v x : R} (hc : Center C) (hx : x*x=x) (hu : u^2+v^2=1)
    (ρ y a b P j : R) :
    (lift ρ u v x y C (C^2) a b P j).J₀ = 0 := by
  have ha := aux_lift (1/2) u v x C (C^2) hx rfl hc hu
  dsimp only at ha
  simp only [Lift.J₀, lift]
  obtain ⟨h1,h2,h3⟩ := ha
  rw [h1,h2,← h3]
  exact (show ∀ a b c : R, (a-a)+(b-b)+(c-2*(1/2*c)) = 0 from by intros; grind) _ _ _

theorem last_three_of_lift {C u v x y : R} (hc : Center C)
    (hx : x*x=x) (hy : y*y=y) (hu : u^2+v^2=1) (ρ τ c N a b P j : R) :
    Twelve ρ τ c N (lift ρ u v x y C (C^2) a b P j) ↔
      LastThree (lift ρ u v x y C (C^2) a b P j) ρ τ c N := by
  unfold Twelve LastThree
  rw [aux_zero hc hx hu, Semiring.add_zero]
  exact and_iff_right (lift_recover hx hy hc _ _ _ _ _ _ _)

section OrderedTwelve
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem twelve_on_type (d : Kind) (ρ τ c N u v C a b P j : R)
    (hc : Center C) (hu : u^2+v^2=1) (hτ : 0 ≤ τ) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1/128) (hs : 0 ≤ c) :
    Twelve ρ τ c N (lift ρ u v (typeX d) (typeY d) C (C^2) a b P j) ↔
      j=0 ∧ Shape d C τ a b P := by
  have hx : (typeX d : R)*typeX d=typeX d := by cases d <;> simp only [typeX] <;> grind
  have hy : (typeY d : R)*typeY d=typeY d := by cases d <;> simp only [typeY] <;> grind
  rw [last_three_of_lift hc hx hy hu, lift_iff_shape d ρ τ c N u v C a b P j hc hu hτ hρ hρ' hs]

/-- Full classification on the three admissible binary pairs, including the
unchanged lifted coordinates and the vanishing of the residual j. -/
theorem classify_twelve (l : Lift R) (ρ τ c N : R)
    (hu : l.u^2+l.v^2=1) (hτ : 0 ≤ τ) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1/128) (hs : 0 ≤ c) (hxy : l.x*l.y=0)
    (hl : Twelve ρ τ c N l) :
    ∃ d : Kind, ∃ C a b P : R, Center C ∧ Shape d C τ a b P ∧
      l = lift ρ l.u l.v (typeX d) (typeY d) C (C^2) a b P 0 := by
  obtain ⟨hx,hy,hc,hL⟩ := recover_lift l ρ hl.1
  obtain ⟨d,dx,dy⟩ := classify hx hy hxy
  rw [dx,dy] at hL
  have ht := hL ▸ hl
  obtain ⟨hj,hshape⟩ := (twelve_on_type d _ _ _ _ _ _ _ _ _ _ _ hc hu hτ hρ hρ' hs).mp ht
  rw [hj] at hL
  exact ⟨d,l.C,l.a,l.b,l.P ρ,hc,hshape,hL⟩

theorem twelve_samples (d : Kind) (ρ τ c N u v C : R)
    (hc : Center C) (hu : u^2+v^2=1) (hτ : 0 ≤ τ) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1/128) (hs : 0 ≤ c) :
    Twelve ρ τ c N (lift ρ u v (typeX d) (typeY d) C (C^2) (C*r₁ d) (C*r₂ d)
      (τ*πd d*(1+C^2)) 0) := by
  exact (twelve_on_type d _ _ _ _ _ _ _ _ _ _ _ hc hu hτ hρ hρ' hs).mpr
    ⟨rfl, sample hc d τ⟩

end OrderedTwelve


/- A quantitative exclusion of the fourth binary pair. We take τ ≤ 1/4096,
0 < ρ ≤ 1/128, 0 ≤ c ≤ ρ and N ≥ 150. All estimates hold on the full unit
circle. They do not use compactness of a component or a local chart. -/

section Fourth
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

private def Box (A x : R) := -A ≤ x ∧ x ≤ A

omit [IsCharP R 0] in
private theorem bound_product {A B x y : R} (hx : Box A x) (hy : Box B y) :
    Box (A*B) (x*y) := by
  unfold Box at *
  have hn : 0 ≤ A := by grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hy.1 hn
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hy.2 hn
  by_cases h : 0 ≤ y
  · have hl := OrderedRing.mul_le_mul_of_nonneg_right hx.1 h
    have hu := OrderedRing.mul_le_mul_of_nonneg_right hx.2 h
    grind
  · have hy' : y ≤ 0 := by grind
    have hl := OrderedRing.mul_le_mul_of_nonpos_right hx.1 hy'
    have hu := OrderedRing.mul_le_mul_of_nonpos_right hx.2 hy'
    grind

private theorem tables_bound {τ C : R} (hc : Center C) (hτ : 0 ≤ τ)
    (ht : τ ≤ 1/4096) :
    Box (1/8) (m₁ τ) ∧ Box 1 ((tab₁ τ).eval 1 1 C (C^2)) ∧
    Box 1 ((tab₂ τ).eval 1 1 C (C^2)) ∧ Box 1 (tab₂ τ).m ∧ Box 1 ((tab₂ τ).n C (C^2)) := by
  have h0 : 0 ≤ τ^2 := OrderedRing.sq_nonneg
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left ht hτ
  rcases hc with h|h|h|h <;> subst C <;>
    simp only [Box, Table.eval, Table.n, Table.m, tab₁, tab₂, onTypes, digitRow,
      Triple.eval, Triple.diff, r₁, r₂, g, πd, m₁] <;> grind

private theorem g_linear_bound (a b : R) {C : R} (hc : Center C) :
    (a^2+b^2)/512 - 512 ≤ g (F₁ a b) (F₂ a b) - 2*C*g a b := by
  have hg := g_bound a b
  have h₁ : 0 ≤ (a-512*C)^2 := OrderedRing.sq_nonneg
  have h₂ : 0 ≤ (b-544*C)^2 := OrderedRing.sq_nonneg
  have h3 : C^2 ≤ 1/2 := by rcases hc with k|k|k|k <;> subst C <;> grind
  have h4 : C^2 ≤ 3/8 := by rcases hc with k|k|k|k <;> subst C <;> grind
  unfold g at *
  grind

private theorem f_linear_bound (a b : R) {C : R} (hc : Center C) :
    -(a^2+b^2)-1 ≤ F₁ a b - 2*C*a := by
  have h₁ : 0 ≤ (a-C)^2 := OrderedRing.sq_nonneg
  have h₂ : 0 ≤ (a+b)^2 := OrderedRing.sq_nonneg
  have h₃ : C^2 ≤ 1 := by rcases hc with k|k|k|k <;> subst C <;> grind
  have h₄ : 0 ≤ a^2 := OrderedRing.sq_nonneg
  have h₅ : 0 ≤ b^2 := OrderedRing.sq_nonneg
  unfold F₁
  grind

private theorem row_two_bound {C τ : R} (a b P : R) (hc : Center C)
    (hτ : 0 ≤ τ) (ht : τ ≤ 1/4096)
    (hg : Box 1 (G₁ (tab₁ τ) 1 1 C (C^2) a b P)) :
    7/8*P^2-67 ≤ G₂ (tab₂ τ) τ 1 1 C (C^2) a b P := by
  obtain ⟨_, h1, h2, _⟩ := tables_bound hc hτ ht
  have h₁ := g_linear_bound a b hc
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (f_linear_bound a b hc) hτ
  have h₃ : 0 ≤ (P-(1+C^2)/2)^2 := OrderedRing.sq_nonneg
  have h₄ : ((1+C^2)/2)^2 ≤ 1 := by rcases hc with h|h|h|h <;> subst C <;> grind
  have h₅ : 0 ≤ a^2 := OrderedRing.sq_nonneg
  have h₆ : 0 ≤ b^2 := OrderedRing.sq_nonneg
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_right ht (show 0 ≤ a^2+b^2 from by grind)
  unfold Box at hg h1 h2
  unfold G₁ at hg
  unfold G₂
  grind


private theorem fourth_bounds {ρ τ u v C a b P j : R}
    (hc : Center C) (hu : u^2+v^2=1) (hτ : 0 ≤ τ) (ht : τ ≤ 1/4096)
    (hρ : 0 < ρ) (hr : ρ ≤ 1/128)
    (h1 : (lift ρ u v 1 1 C (C^2) a b P j).L₁ ρ (tab₁ τ) = 0)
    (hk : (lift ρ u v 1 1 C (C^2) a b P j).k₁ ρ (tab₁ τ) = 0) :
    Box 1 j ∧ Box 1 (G₁ (tab₁ τ) 1 1 C (C^2) a b P) := by
  have hm := (tables_bound hc hτ ht).1
  have hb := slope_control hc hτ hu (show (1:R)*1=1 from by grind) (Std.le_of_lt hρ) hr
  have ub : Box 1 u := unit_clock hu
  have rb : Box (1/128) ρ := by unfold Box; grind
  have rub := bound_product rb ub
  have hB : Box (1/6) (m₁ τ-ρ*u) := by unfold Box at *; grind
  have hU := bound_product ub hB
  have hq := bound_product hU hU
  have he := slope_identity ρ τ u v 1 1 C a b P j (by grind)
  dsimp only at he
  rw [h1, hk] at he
  have hE : Box (1/72) (slope C τ u 1 ρ*j) := by unfold Box at hq ⊢; grind
  have hj : Box 1 j := by
    have hp : 0 < slope C τ u 1 ρ := by grind
    unfold Box at hE ⊢
    constructor
    · apply Classical.byContradiction
      intro hn
      have h := OrderedRing.mul_lt_mul_of_pos_left (show j < -1 from by grind) hp
      grind
    · apply Classical.byContradiction
      intro hn
      have h := OrderedRing.mul_lt_mul_of_pos_left (show 1 < j from by grind) hp
      grind
  refine ⟨hj, ?_⟩
  rw [L₁_identity _ _ _ _ _ _ _ _ _ _ _ (by grind), (table_one C τ).1] at h1
  unfold Box at hj hU ⊢
  grind

private theorem fourth_lower {ρ τ u v C a b P j : R}
    (hc : Center C) (hu : u^2+v^2=1) (hτ : 0 ≤ τ) (ht : τ ≤ 1/4096)
    (hρ : 0 < ρ) (hr : ρ ≤ 1/128)
    (h1 : (lift ρ u v 1 1 C (C^2) a b P j).L₁ ρ (tab₁ τ) = 0)
    (hk : (lift ρ u v 1 1 C (C^2) a b P j).k₁ ρ (tab₁ τ) = 0) :
    7/8*P^2-69 ≤ (lift ρ u v 1 1 C (C^2) a b P j).L₂ ρ τ (tab₂ τ) ∧
    -75-P^2/4 ≤ (lift ρ u v 1 1 C (C^2) a b P j).k₂ ρ τ (tab₁ τ) (tab₂ τ) := by
  obtain ⟨hj,hg⟩ := fourth_bounds hc hu hτ ht hρ hr h1 hk
  obtain ⟨_,_,_,hm,hn⟩ := tables_bound hc hτ ht
  have hb := row_two_bound a b P hc hτ ht hg
  have ub : Box 1 u := unit_clock hu
  have rb : Box 1 ρ := by unfold Box; grind
  have hmU := bound_product hm ub
  have hrj := bound_product rb hj
  constructor
  · rw [L₂_identity _ _ _ _ _ _ _ _ _ _ _ _ (by grind) (by grind)]
    unfold Box at hmU hrj
    grind
  · rw [k₂_identity]
    have hU : 0 ≤ u^2 := OrderedRing.sq_nonneg
    have hV : 0 ≤ v^2 := OrderedRing.sq_nonneg
    have hP : 0 ≤ P^2 := OrderedRing.sq_nonneg
    have hN := OrderedRing.mul_nonneg (Std.le_of_lt hρ) hU
    have hU' := OrderedRing.mul_le_mul_of_nonneg_left (show u^2 ≤ 1 from by grind) (Std.le_of_lt hρ)
    have hN' := OrderedRing.mul_le_mul_of_nonneg_left
      (show -67 ≤ G₂ (tab₂ τ) τ 1 1 C (C^2) a b P from by grind) hN
    have hg' := bound_product hmU hg
    have hj' := bound_product hn hj
    have hju := bound_product hrj ub
    have hut := bound_product hju hju
    have hpos := OrderedRing.mul_nonneg (Std.le_of_lt hρ) (OrderedRing.sq_nonneg (a := j))
    have hs : 0 ≤ (P/2+2*ρ*u*j)^2 := OrderedRing.sq_nonneg
    unfold Box at hg' hj' hut
    grind

/-- The fourth pair is impossible, uniformly in the remaining variables. -/
theorem exclude_fourth {ρ τ c N u v C a b P j : R}
    (hc : Center C) (hu : u^2+v^2=1) (hτ : 0 ≤ τ) (ht : τ ≤ 1/4096)
    (hρ : 0 < ρ) (hr : ρ ≤ 1/128) (hs : 0 ≤ c) (hs' : c ≤ ρ) (hN : 150 ≤ N) :
    ¬ LastThree (lift ρ u v 1 1 C (C^2) a b P j) ρ τ c N := by
  rintro ⟨h1,hk,hf⟩
  obtain ⟨h2,hk₂⟩ := fourth_lower hc hu hτ ht hρ hr h1 hk
  have hP : 0 ≤ P^2 := OrderedRing.sq_nonneg
  have ha := OrderedRing.mul_le_mul_of_nonneg_left h2 (Std.le_of_lt hρ)
  have hb := OrderedRing.mul_le_mul_of_nonneg_left hk₂ hs
  have hc' := OrderedRing.mul_le_mul_of_nonneg_right hs' hP
  have hd := OrderedRing.mul_nonneg (Std.le_of_lt hρ) hP
  have he := OrderedRing.mul_le_mul_of_nonneg_left hN (Std.le_of_lt hρ)
  dsimp only [lift] at ha hb hf
  grind


theorem valid_pair (l : Lift R) (ρ τ c N : R) (hu : l.u^2+l.v^2=1)
    (hτ : 0 ≤ τ) (ht : τ ≤ 1/4096) (hρ : 0 < ρ) (hr : ρ ≤ 1/128)
    (hs : 0 ≤ c) (hs' : c ≤ ρ) (hN : 150 ≤ N) (hl : Twelve ρ τ c N l) :
    l.x*l.y=0 := by
  obtain ⟨hx,hy,hc,hL⟩ := recover_lift l ρ hl.1
  rcases binary hx with x0|x1
  · rw [x0, Semiring.zero_mul]
  rcases binary hy with y0|y1
  · rw [y0, Semiring.mul_zero]
  rw [x1,y1] at hL
  have hh := hL ▸ hl
  have hf := (last_three_of_lift hc (show (1:R)*1=1 from by grind)
    (show (1:R)*1=1 from by grind) hu _ _ _ _ _ _ _ _).mp hh
  exact (exclude_fourth hc hu hτ ht hρ hr hs hs' hN hf).elim

/-- Classification of all zeros of the initial twelve quadrics on h = 1,
u²+v² = 1. There are no additional branches from the fourth binary pair.
This is a description by plane equations and does not assert that each plane
equation cuts out a single regular oval. -/
theorem all_zeros (l : Lift R) (ρ τ c N : R) (hu : l.u^2+l.v^2=1)
    (hτ : 0 ≤ τ) (ht : τ ≤ 1/4096) (hρ : 0 < ρ) (hr : ρ ≤ 1/128)
    (hs : 0 ≤ c) (hs' : c ≤ ρ) (hN : 150 ≤ N) :
    Twelve ρ τ c N l ↔
      ∃ d : Kind, ∃ C a b P : R, Center C ∧ Shape d C τ a b P ∧
       l = lift ρ l.u l.v (typeX d) (typeY d) C (C^2) a b P 0 := by
  constructor
  · intro hl
    exact classify_twelve l ρ τ c N hu hτ hρ hr hs
      (valid_pair l ρ τ c N hu hτ ht hρ hr hs hs' hN hl) hl
  · rintro ⟨d,C,a,b,P,hc,hsh,he⟩
    rw [he]
    exact (twelve_on_type d _ _ _ _ _ _ _ _ _ _ _ hc hu hτ hρ hr hs).mpr ⟨rfl,hsh⟩

end Fourth


/- From the positive definite combination to a quantitative sign estimate.
The constants are deliberately loose and independent of the two digits. -/

section Size
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

private theorem elementary_bound (s v Q A B : R)
    (hq : 0 ≤ Q) (ha : 0 < A) (hb : 1/32 ≤ B)
    (h : s^2 + A*v = 0) (he : Q/256 ≤ s+B*v) :
    Q ≤ 8192*A := by
  have hs : 0 ≤ s^2 := OrderedRing.sq_nonneg
  have hv : v ≤ 0 := by
    apply Classical.byContradiction
    intro ht
    have hm := OrderedRing.mul_pos ha (show 0 < v from by grind)
    grind
  have hm := OrderedRing.mul_le_mul_of_nonpos_right hb hv
  have h₁ : Q/256 ≤ s+1/32*v := by grind
  have h₂ : 0 ≤ s+1/32*v := by grind
  have h₃ := OrderedRing.mul_nonneg (Std.le_of_lt ha) h₂
  have h₄ : 0 ≤ (s-32*A)^2 := OrderedRing.sq_nonneg
  have h₅ : s ≤ 32*A := by
    apply Classical.byContradiction
    intro hh
    have hpos : 0 < s := by grind
    have hm' := OrderedRing.mul_lt_mul_of_pos_left (show 32*A < s from by grind) hpos
    grind
  grind

theorem spread (d : Kind) {C τ a b : R} (hc : Center C) (hτ : 0 < τ)
    (hr : reduced d C τ a b = 0) :
    (a-C*r₁ d)^2 + (b-C*r₂ d)^2 ≤ 32768*τ := by
  have he := combined_bound d C a b
  have hs : 0 ≤ (a-C*r₁ d)^2 := OrderedRing.sq_nonneg
  have ht : 0 ≤ (b-C*r₂ d)^2 := OrderedRing.sq_nonneg
  have hu : 0 < τ*(1+C^2)^2 := OrderedRing.mul_pos hτ (OrderedRing.sq_pos (simple_center hc).2.1)
  have hb : (1/32:R) ≤ δ d/σ d := by rw [coeff_eq]; cases d <;> simp only [coeff] <;> grind
  unfold reduced at hr
  have hq := elementary_bound _ _ _ _ _ (show 0 ≤ (a-C*r₁ d)^2+(b-C*r₂ d)^2 by grind)
    hu hb hr he
  have h4 : (1+C^2)^2 ≤ 4 := by rcases hc with h|h|h|h <;> subst C <;> grind
  have hh := OrderedRing.mul_le_mul_of_nonneg_left h4 (Std.le_of_lt hτ)
  grind

theorem plane_spread (d : Kind) {C τ t H : R} (hc : Center C) (hτ : 0 < τ)
    (hr : reduced d C τ (A₁ d C t H) (A₂ d C t H) = 0) :
    t^2 ≤ 131072*τ ∧ H^2 ≤ 524288*τ := by
  let a := A₁ d C t H - C*r₁ d
  let b := A₂ d C t H - C*r₂ d
  have hq : a^2+b^2 ≤ 32768*τ := spread d hc hτ hr
  have ha : 0 ≤ a^2 := OrderedRing.sq_nonneg
  have hb : 0 ≤ b^2 := OrderedRing.sq_nonneg
  have hp : 0 ≤ (a+b)^2 := OrderedRing.sq_nonneg
  have hm : 0 ≤ (a-b)^2 := OrderedRing.sq_nonneg
  have hL := (second_labels d C t H _ _).mp ⟨rfl,rfl⟩
  have hX : M₁ a b = q d*t := by
    unfold a b M₁
    unfold M₁ at hL
    have h := (type_facts (R := R) d).2.2.1
    unfold M₁ at h
    grind
  have hY : M₂ a b = p d*t+H := by
    unfold a b M₂
    unfold M₂ at hL
    have h := (type_facts (R := R) d).2.2.2.1
    unfold M₂ at h
    grind
  have ht : (q d*t)^2 ≤ 4*(a^2+b^2) := by rw [← hX]; unfold M₁; grind
  have hy : (p d*t+H)^2 ≤ 4*(a^2+b^2) := by rw [← hY]; unfold M₂; grind
  have ht0 : 0 ≤ t^2 := OrderedRing.sq_nonneg
  have hH : 0 ≤ (2*p d*t+H)^2 := OrderedRing.sq_nonneg
  have hextra : 0 ≤ (2*p d*t+H)^2 := hH
  have hr' : (p d*t)^2 ≤ 3*(a^2+b^2) := by
    rw [show (p d*t)^2 = (p d/q d)^2*(q d*t)^2 from by
        cases d <;> simp only [p,q] <;> grind, ← hX]
    unfold M₁
    cases d <;> simp only [p,q] <;> grind
  have hlow : t^2 ≤ (q d*t)^2 := by cases d <;> simp only [q] <;> grind
  grind

private theorem small_box {x : R} (h : x^2 ≤ 1/1024) : Box (1/32) x := by
  have h₁ : 0 ≤ (x-1/32)^2 := OrderedRing.sq_nonneg
  have h₂ : 0 ≤ (x+1/32)^2 := OrderedRing.sq_nonneg
  unfold Box
  grind

theorem plane_sign (d : Kind) {C τ t H : R} (hc : Center C) (hτ : 0 < τ)
    (ht : τ ≤ 1/1073741824)
    (hr : reduced d C τ (A₁ d C t H) (A₂ d C t H) = 0) :
    (t = 0 ∧ H = 0) ∨ 0 < C*H := by
  by_cases hn : H=0
  · subst H
    exact Or.inl ⟨(unique_contact d C τ t).mp hr,rfl⟩
  right
  obtain ⟨h1,h2⟩ := plane_spread d hc hτ hr
  have hb1 : Box (1/32) t := small_box (by grind)
  have hb2 : Box (1/32) H := small_box (by grind)
  have he : Box (15/4) (η d*t+χ d*H) := by
    unfold Box at hb1 hb2 ⊢
    cases d <;> simp only [η,χ] <;> grind
  have hσ : 50 ≤ (σ d : R) := by cases d <;> simp only [σ] <;> grind
  have hC : C ≤ -3/32 ∨ 3/32 ≤ C := by rcases hc with h|h|h|h <;> subst C <;> grind
  have hu : 0 < τ*(1+C^2)^2 := OrderedRing.mul_pos hτ (OrderedRing.sq_pos (simple_center hc).2.1)
  unfold reduced at hr
  rw [projected_w] at hr
  have hs : 0 ≤ (g (B₁ d C (A₁ d C t H) (A₂ d C t H)) (B₂ d C (A₁ d C t H) (A₂ d C t H)))^2 :=
    OrderedRing.sq_nonneg
  have hW : H*(η d*t+χ d*H-σ d*C) ≤ 0 := by
    apply Classical.byContradiction
    intro hm
    have := OrderedRing.mul_pos hu (show 0 < H*(η d*t+χ d*H-σ d*C) from by grind)
    grind
  unfold Box at he
  rcases hC with h|h
  · have h₃ := OrderedRing.mul_le_mul_of_nonpos_right hσ (show C ≤ 0 from by grind)
    have hm : 0 < η d*t+χ d*H-σ d*C := by grind
    have hn' : H < 0 := by
      apply Classical.byContradiction
      intro h0
      have := OrderedRing.mul_pos (show 0 < H from by grind) hm
      grind
    exact OrderedRing.mul_pos_of_neg_of_neg (by grind) hn'
  · have h₃ := OrderedRing.mul_le_mul_of_nonneg_right hσ (show 0 ≤ C from by grind)
    have hm : η d*t+χ d*H-σ d*C < 0 := by grind
    have hn' : 0 < H := by
      apply Classical.byContradiction
      intro h0
      have := OrderedRing.mul_pos_of_neg_of_neg (show H < 0 from by grind) hm
      grind
    exact OrderedRing.mul_pos (by grind) hn'


theorem J_bound (d : Kind) {C τ t H : R} (hc : Center C) (hτ : 0 < τ)
    (ht : τ ≤ 1/1073741824)
    (hr : reduced d C τ (A₁ d C t H) (A₂ d C t H) = 0) :
    -4 ≤ J d C τ t H ∧ J d C τ t H ≤ 4 := by
  obtain ⟨h1,h2⟩ := plane_spread d hc hτ hr
  have hb1 : Box (1/32) t := small_box (by grind)
  have hb2 : Box (1/32) H := small_box (by grind)
  have hd : Box 8 (K d C t H) ∧ Box 64 (σ d*C-η d*t-χ d*H) := by
    unfold Box at hb1 hb2 ⊢
    rcases hc with h|h|h|h <;> subst C <;>
      cases d <;> simp only [K, μ, ν, δ, σ, η, χ] <;> grind
  have hA : Box (1/1024) (τ*(1+C^2)^2) := by
    unfold Box
    rcases hc with h|h|h|h <;> subst C <;> grind
  have hB := bound_product hA hd.2
  have hC := bound_product hb2 hd.1
  have hD : Box (1/8) (2*α d*t^2) := by
    have h₀ : 0 ≤ t^2 := OrderedRing.sq_nonneg
    unfold Box
    cases d <;> simp only [α,g,r₁,r₂] <;> grind
  have hE : Box (3/8) (2*α d*t^2+H*K d C t H) := by unfold Box at hC hD ⊢; grind
  have hF := bound_product hd.1 hE
  unfold Box at hB hF
  unfold J
  grind

/-- Choose W = |H|. The uniform coefficient 4 suffices for all twelve curves. -/
theorem quartic_bound (d : Kind) {C τ t H W : R} (hc : Center C) (hτ : 0 < τ)
    (ht : τ ≤ 1/1073741824)
    (hr : reduced d C τ (A₁ d C t H) (A₂ d C t H) = 0)
    (hW : -W ≤ H ∧ H ≤ W) : t^4 ≤ 4*W := by
  have h₁ := bound_product (show Box W H from hW)
    (show Box 4 (J d C τ t H) from J_bound d hc hτ ht hr)
  have h₂ := (reduced_iff d C τ t H).mp hr
  have h₃ : 0 ≤ t^4 := by
    have : 0 ≤ (t^2)^2 := OrderedRing.sq_nonneg
    grind
  have h₄ : 1 ≤ (α d : R)^2 := by cases d <;> simp only [α,g,r₁,r₂] <;> grind
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_right h₄ h₃
  unfold Box at h₁
  rw [h₂] at h₁
  grind

private theorem root_box {x Δ : R} (hΔ : 0 < Δ) (hx : x^2 ≤ Δ^2/16) :
    -Δ/4 ≤ x ∧ x ≤ Δ/4 := by
  have h₁ : 0 ≤ (x-Δ/4)^2 := OrderedRing.sq_nonneg
  have h₂ : 0 ≤ (x+Δ/4)^2 := OrderedRing.sq_nonneg
  constructor
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_lt_mul_of_pos_left (show x < -Δ/4 from by grind) hΔ
    grind
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_lt_mul_of_pos_left (show Δ/4 < x from by grind) hΔ
    grind

theorem shrink_to_digit (d : Kind) {C τ t H Δ : R} (hc : Center C) (hτ : 0 < τ)
    (hΔ : 0 < Δ) (ht : τ ≤ Δ^2/8388608)
    (hr : reduced d C τ (A₁ d C t H) (A₂ d C t H) = 0) :
    (-Δ/4 ≤ t ∧ t ≤ Δ/4) ∧ (-Δ/4 ≤ H ∧ H ≤ Δ/4) := by
  obtain ⟨h1,h2⟩ := plane_spread d hc hτ hr
  exact ⟨root_box hΔ (by grind), root_box hΔ (by grind)⟩

end Size


/- Assembly of the twelve plane descriptions. -/

def planeP (d : Kind) (C τ t H : R) : R :=
  (α d*t^2 + H*K d C t H + τ*πd d*(1+C^2)^2) / (1+C^2)

def planeLift (d : Kind) (C τ ρ u v t H : R) : Lift R :=
  lift ρ u v (typeX d) (typeY d) C (C^2) (A₁ d C t H) (A₂ d C t H) (planeP d C τ t H) 0

theorem read_plane (d : Kind) (C t H : R) :
    M₁ (A₁ d C t H) (A₂ d C t H)/q d-C = t ∧
    M₂ (A₁ d C t H) (A₂ d C t H) - p d*(C+t) = H := by
  cases d <;> simp only [A₁,A₂,r₁,r₂,M₁,M₂,q,p] <;> grind

theorem write_plane (d : Kind) (C a b : R) :
    let t := M₁ a b/q d-C
    let H := M₂ a b-p d*(C+t)
    a = A₁ d C t H ∧ b = A₂ d C t H := by
  dsimp only
  cases d <;> simp only [A₁,A₂,r₁,r₂,M₁,M₂,q,p] <;> grind

omit [IsCharP R 0] in
private theorem solveP (x y p : R) (hx : x ≠ 0) : x*p = y ↔ p=y/x := by
  rw [Field.div_eq_mul_inv]
  constructor
  · intro h
    rw [← h, CommRing.mul_comm x p, Semiring.mul_assoc, Field.mul_inv_cancel hx, Semiring.mul_one]
  · intro h
    rw [h, CommRing.mul_comm y, ← Semiring.mul_assoc, Field.mul_inv_cancel hx, Semiring.one_mul]

theorem shape_plane (d : Kind) {C : R} (hc : Center C) (τ t H P : R) :
    Shape d C τ (A₁ d C t H) (A₂ d C t H) P ↔
    P=planeP d C τ t H ∧ reduced d C τ (A₁ d C t H) (A₂ d C t H) = 0 := by
  rw [shape_iff hc, projected_g, solveP _ _ _ (simple_center hc).2.1]
  rfl

/-- A zero on the unit circle lies on precisely the prescribed union of
lifted plane curves. The plane equations and the observations do not depend
on the clock coordinates. -/
theorem plane_classification [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R]
    [OrderedRing R] (l : Lift R) (ρ τ c N : R) (hu : l.u^2+l.v^2=1)
    (hτ : 0 ≤ τ) (ht : τ ≤ 1/4096) (hρ : 0 < ρ) (hr : ρ ≤ 1/128)
    (hs : 0 ≤ c) (hs' : c ≤ ρ) (hN : 150 ≤ N) :
    Twelve ρ τ c N l ↔
      ∃ d : Kind, ∃ C t H : R, Center C ∧
       reduced d C τ (A₁ d C t H) (A₂ d C t H) = 0 ∧
       l = planeLift d C τ ρ l.u l.v t H := by
  rw [all_zeros l ρ τ c N hu hτ ht hρ hr hs hs' hN]
  constructor
  · rintro ⟨d,C,a,b,P,hc,hsh,he⟩
    let t := M₁ a b/q d-C
    let H := M₂ a b-p d*(C+t)
    have hab : a=A₁ d C t H ∧ b=A₂ d C t H := write_plane d C a b
    have hz := (shape_plane d hc τ t H P).mp (by rw [← hab.1,← hab.2]; exact hsh)
    refine ⟨d,C,t,H,hc,hz.2,?_⟩
    unfold planeLift
    rw [← hab.1,← hab.2,← hz.1]
    exact he
  · rintro ⟨d,C,t,H,hc,hz,he⟩
    exact ⟨d,C,_,_,_,hc,(shape_plane d hc τ t H _).mpr ⟨rfl,hz⟩,he⟩

