module

public import Starting.Infinity
public import Starting.Quadrics
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! The explicit positive row in the thirteen-coordinate construction.
Multiplication of two linear forms below is the only product of variable
forms. It constructs a continuous homogeneous quadratic form. -/

open Filter Topology
noncomputable section
namespace Starting.Concrete
open Quadrics Infinity

abbrev U := EuclideanSpace ℝ (Fin 13)
abbrev Z := EuclideanSpace ℝ (Fin 2)
abbrev V := Variables Z U

structure Form (n : ℕ) where
  eval : V → ℝ
  cont : Continuous eval
  scale : ∀ a : ℝ, ∀ w, eval (a • w) = a^n * eval w

abbrev Lin := Form 1
abbrev Quad := Form 2

namespace Form
variable {n : ℕ}

instance : Add (Form n) := ⟨fun f g ↦
  ⟨fun w => f.eval w + g.eval w, f.cont.add g.cont,
    fun a w => by simp only [f.scale, g.scale, mul_add]⟩⟩
instance : Sub (Form n) := ⟨fun f g ↦
  ⟨fun w => f.eval w - g.eval w, f.cont.sub g.cont,
    fun a w => by simp only [f.scale, g.scale, mul_sub]⟩⟩
instance : SMul ℝ (Form n) := ⟨fun t f ↦
  ⟨fun w => t * f.eval w, continuous_const.mul f.cont,
    fun a w => by simp only [f.scale, mul_left_comm t]⟩⟩
instance : HMul Lin Lin Quad := ⟨fun f g ↦
  ⟨fun w => f.eval w * g.eval w, f.cont.mul g.cont,
    fun a w => by simp only [f.scale, g.scale, pow_one]; ring⟩⟩
@[simp] theorem add (f g : Form n) (w : V) :
    (f+g).eval w = f.eval w + g.eval w := rfl
@[simp] theorem sub (f g : Form n) (w : V) :
    (f-g).eval w = f.eval w - g.eval w := rfl
@[simp] theorem smul (t : ℝ) (f : Form n) (w : V) :
    (t • f).eval w = t * f.eval w := rfl
@[simp] theorem mul (f g : Lin) (w : V) :
    (f*g).eval w = f.eval w * g.eval w := rfl

end Form

def h : Lin := ⟨Prod.fst, continuous_fst, by intros; simp⟩
def z (i : Fin 2) : Lin := ⟨fun w => w.2.1 i, by fun_prop, by intros; simp⟩
def coord (i : Fin 13) : Lin := ⟨fun w => w.2.2 i, by fun_prop, by intros; simp⟩

local notation "u" => z 0
local notation "v" => z 1
local notation "x" => coord 0
local notation "y" => coord 1
local notation "X" => coord 2
local notation "Y" => coord 3
local notation "a" => coord 4
local notation "b" => coord 5
local notation "R" => coord 6
local notation "Z₀" => coord 7
local notation "C'" => coord 8
local notation "D'" => coord 9
local notation "a'" => coord 10
local notation "b'" => coord 11
local notation "P'" => coord 12

def B : Quad := x*x - h*x + (y*y - h*y)
def xi : Quad := u*Z₀ - v*(C'+D')
def D : Quad := X*X + x*C' - (1/4:ℝ) • xi - (h*Y - (1/2:ℝ) • (u*x)) +
    (Y*Y - x*D' - (1/4:ℝ) • xi - ((-6669/1048576:ℝ) • (h*h) +
      (165/4096:ℝ) • (h*X + (1/2:ℝ) • (u*x)) +
      (155/512:ℝ) • (h*Y - (1/2:ℝ) • (u*x))))
def G : Quad := h*Z₀ - (u*x + v*(X+Y))

def Fst (i j : Lin) : Quad := i*i + (101/102:ℝ) • (i*j)
def Gf (i j : Lin) : Quad := Fst i j + (17/16:ℝ) • Fst j i
def Gl (i j : Lin) : Lin := i + (17/16:ℝ) • j
def affine (f : Table ℝ) : Quad :=
  f.base.a • (h*h) + f.base.b • (h*X + (1/2:ℝ) • (u*x)) +
  f.base.c • (h*Y - (1/2:ℝ) • (u*x)) +
  x*(f.xt.a • h + f.xt.b • X + f.xt.c • Y) +
  y*(f.yt.a • h + f.yt.b • X + f.yt.c • Y) + ((f.xt.b-f.xt.c)*(1/2)) • (u*x)

def L₁ (ρ : ℝ) (f : Table ℝ) : Quad :=
  Gf a b - (2:ℝ) • (X*Gl a b + (1/2:ℝ) • (x*Gl a' b')) +
    affine f - (h*R - ρ • (u*y)) - (Y*R - (1/2:ℝ) • (x*P') - ρ • (y*D'))
def L₂ (ρ τ : ℝ) (f : Table ℝ) : Quad :=
  R*R - (2*ρ) • (y*P') - ρ • (u*R - h*P') +
    τ • (Fst a b - (2:ℝ) • (X*a + (1/2:ℝ) • (x*a'))) + affine f

def J : Quad :=
  let Vs := v*Y - (1/2:ℝ) • (v*Z₀ - h*(X+Y) + u*(C'+D'))
  let Ws := (-6669/1048576:ℝ) • (h*v) + (165/4096:ℝ) • (h*Z₀ - u*x - Vs) +
    (155/512:ℝ) • Vs
  let Hs := x*(C'-D') - xi + Vs + Z₀*(Y-X) - Ws
  (C'*C'-u*D') +
  (D'*D'- ((-6669/1048576:ℝ) • (u*u) + (165/4096:ℝ) • (u*C') +
    (155/512:ℝ) • (u*D'))) +
  (Z₀*Z₀ - xi - (X+Y)*(X+Y) + (C'+D')*(C'+D') - (2:ℝ) • Hs)

def Q (ρ τ N : ℝ) : Quad :=
  L₁ ρ (tab₁ τ) + (L₂ ρ τ (tab₂ τ) + N • (x*y) + J)

def lin (f : Triple ℝ) : Lin := f.a • u + f.b • C' + f.c • D'
def uG (f : Table ℝ) : Quad :=
  let cross := (101/204:ℝ) • (a*b'+b*a')
  (a*a'+cross) + (17/16:ℝ) • (b*b'+cross) - (2:ℝ) • (C'*Gl a b) +
    h*lin f.base + x*lin f.xt + y*lin f.yt - h*P' - Y*P'
def weighted (ρ : ℝ) (f : Table ℝ) : Quad :=
  let xc := (2:ℝ) • (h*D'-X*C')
  let xd := (2:ℝ) • (Y*C'-X*D')-xc
  ρ • (u*lin f.base + f.xt.a • xi + f.xt.b • xc + f.xt.c • xd) +
    f.yt.a • (u*R-h*P') + f.yt.b • (R*C'-X*P') + f.yt.c • (R*D'-Y*P')
def K₁ (ρ : ℝ) (f : Table ℝ) : Quad :=
  ρ • (Gf a' b' - (2:ℝ) • (C'*Gl a' b') - (u+D')*P') + weighted ρ f - f.m • uG f
def K₂ (ρ τ : ℝ) (f₁ f₂ : Table ℝ) : Quad :=
  ρ • (P'*P' + τ • (Fst a' b' - (2:ℝ) • (C'*a'))) + weighted ρ f₂ - f₂.m • uG f₁
def A (ρ τ : ℝ) : Quad := K₁ ρ (tab₁ τ) + K₂ ρ τ (tab₁ τ) (tab₂ τ)

def axis (f : Quad) (w : U) := f.eval (0,0,w)

theorem axis_cont (f : Quad) : Continuous (axis f) :=
  f.cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

theorem axis_scale (f : Quad) (s : ℝ) (w : U) :
    axis f (s • w) = s^2 * axis f w := by
  simpa [axis,Prod.smul_mk] using f.scale s (0,0,w)

def p (τ i j : ℝ) := g (F₁ i j) (F₂ i j) + τ * F₁ i j

theorem p_bound (τ i j : ℝ) (ht : 0 ≤ τ) (ht' : τ ≤ 1/4096) :
    (i^2+j^2)/512 ≤ p τ i j := by
  have hf : 0 ≤ F₁ i j + (i^2+j^2) := by
    unfold F₁
    nlinarith [sq_nonneg (i+j)]
  unfold p
  linarith [g_bound i j, mul_nonneg ht hf,
    mul_nonneg (sub_nonneg.mpr ht') (add_nonneg (sq_nonneg i) (sq_nonneg j)),
    sq_nonneg i, sq_nonneg j]

theorem B_axis (w : U) : axis B w = w 0 ^ 2 + w 1 ^ 2 := by
  simp [B,axis,h,coord,sq]

theorem B_kernel {w : U} (hb : axis B w = 0) : w 0 = 0 ∧ w 1 = 0 := by
  rw [B_axis] at hb
  constructor <;> nlinarith

theorem D_axis {w : U} (hb : axis B w = 0) : axis D w = w 2 ^ 2 + w 3 ^ 2 := by
  simp [axis,D,xi,h,z,coord,(B_kernel hb).1,sq]

theorem D_kernel {w : U} (hb : axis B w = 0) (hd : axis D w = 0) :
    w 2 = 0 ∧ w 3 = 0 := by
  rw [D_axis hb] at hd
  constructor <;> nlinarith

set_option maxHeartbeats 1200000 in
theorem Q_axis (ρ τ N : ℝ) {w : U} (hb : axis B w = 0) (hd : axis D w = 0) :
    axis (Q ρ τ N) w =
      p τ (w 4) (w 5) + (w 6)^2 + (w 8)^2 + (w 9)^2 + (w 7)^2 + (w 8+w 9)^2 := by
  obtain ⟨h₀,h₁⟩ := B_kernel hb
  obtain ⟨h₂,h₃⟩ := D_kernel hb hd
  simp [axis,Q,L₁,L₂,affine,Gf,Fst,Gl,J,xi,h,z,coord,h₀,h₁,h₂,h₃,p,g,F₁,F₂]
  ring

theorem Q_bound (ρ τ N : ℝ) (ht : 0 ≤ τ) (ht' : τ ≤ 1/4096) {w : U}
    (hb : axis B w = 0) (hd : axis D w = 0) :
    ((w 4)^2+(w 5)^2)/512 + (w 6)^2 + (w 8)^2 + (w 9)^2 + (w 7)^2 ≤ axis (Q ρ τ N) w := by
  rw [Q_axis ρ τ N hb hd]
  linarith [p_bound τ (w 4) (w 5) ht ht', sq_nonneg (w 8+w 9)]

set_option maxHeartbeats 1500000 in
theorem A_axis (ρ τ : ℝ) {w : U}
    (ht : 0 ≤ τ) (ht' : τ ≤ 1/4096) (hb : axis B w = 0) (hd : axis D w = 0)
    {N : ℝ} (hq : axis (Q ρ τ N) w = 0) :
    axis (A ρ τ) w = ρ * (p τ (w 10) (w 11) + (w 12)^2) ∧
      ∀ k : Fin 13, k.val < 10 → w k = 0 := by
  obtain ⟨h₀,h₁⟩ := B_kernel hb
  obtain ⟨h₂,h₃⟩ := D_kernel hb hd
  have hbnd := Q_bound ρ τ N ht ht' hb hd
  rw [hq] at hbnd
  have h₄ : w 4 = 0 := by nlinarith
  have h₅ : w 5 = 0 := by nlinarith
  have h₆ : w 6 = 0 := by nlinarith
  have h₇ : w 7 = 0 := by nlinarith
  have h₈ : w 8 = 0 := by nlinarith
  have h₉ : w 9 = 0 := by nlinarith
  constructor
  · simp [axis,A,K₁,K₂,weighted,uG,lin,Gf,Fst,Gl,xi,h,z,coord,
      h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,p,g,F₁,F₂]
    ring
  · intro k
    fin_cases k <;> simp [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]

def row (ρ τ N t d e : ℝ) : Quad :=
  Q ρ τ N + t⁻¹ • A ρ τ + d • D + e • B

theorem positive_axis (ρ τ N : ℝ) (hr : 0 < ρ) (ht : 0 ≤ τ) (ht' : τ ≤ 1/4096) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ d : ℝ in atTop, ∀ᶠ e : ℝ in atTop, ∀ w : U,
      w ≠ 0 → 0 < axis (row ρ τ N t d e) w := by
  apply combine_vertical (axis B) (axis D) (axis (Q ρ τ N)) (axis (A ρ τ))
    (axis_cont _) (axis_cont _) (axis_cont _) (axis_cont _)
    (axis_scale _) (axis_scale _) (axis_scale _) (axis_scale _)
  · intro w
    rw [B_axis]
    positivity
  · intro w hb
    rw [D_axis hb]
    positivity
  · intro w hb hd
    exact le_trans (by positivity) (Q_bound ρ τ N ht ht' hb hd)
  · intro w hb hd hq hw
    obtain ⟨ha,he⟩ := A_axis ρ τ ht ht' hb hd hq
    rw [ha]
    apply mul_pos hr
    have h := p_bound τ (w 10) (w 11) ht ht'
    by_contra! hn
    have h₁ : w 10 = 0 := by nlinarith
    have h₂ : w 11 = 0 := by nlinarith
    have h₃ : w 12 = 0 := by nlinarith
    apply hw
    ext k
    change w k = 0
    fin_cases k <;> first | exact he _ (by decide) | exact h₁ | exact h₂ | exact h₃

/-- Proposition 2.2(1) for the actual combined row and the modified recovery
row. The coefficients are selected in order. After each selection the estimate
works for every sufficiently large value of the next coefficient. -/
theorem concrete_control (ρ τ N : ℝ) (hr : 0 < ρ) (ht : 0 ≤ τ) (ht' : τ ≤ 1/4096) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ d : ℝ in atTop, ∀ᶠ e : ℝ in atTop,
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ w : V,
      (row ρ τ N t d e).eval w = 0 → G.eval w + L * clock w = 0 →
      Bound C w ∧ (w ≠ 0 → Strict C w) := by
  filter_upwards [positive_axis ρ τ N hr ht ht'] with t h₁
  filter_upwards [h₁] with d h₂
  filter_upwards [h₂] with e h₃
  let f := row ρ τ N t d e
  obtain ⟨C,hc,W,hw,hL⟩ := control_at_infinity () (fun _ => f.eval)
    (fun _ => G.eval) (fun _ => clock)
    (f.cont.comp continuous_snd) (G.cont.comp continuous_snd) (clock_cont.comp continuous_snd)
    (fun _ => f.scale) (fun _ => G.scale) (fun _ => homogeneous_clock)
    (fun w he => by by_contra hn; exact (h₃ w hn).ne' he) (fun _ => rfl)
  exact ⟨C,hc,hL.mono fun _ hL => hL () (mem_of_mem_nhds hw)⟩

#print axioms concrete_control

/-- The h = 1 chart in the ordering of the manuscript. -/
def entries (q : Z) (w : U) : Lift ℝ :=
  ⟨q 0, q 1,w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9,w 10,w 11,w 12⟩

theorem recovery_chart (q : Z) (w : U) (hr : (entries q w).recover) :
    B.eval (1,q,w) = 0 ∧ D.eval (1,q,w) = 0 ∧ G.eval (1,q,w) = 0 := by
  simp only [Lift.recover, Nine, interp, entries, Xi] at hr
  obtain ⟨h₁,h₂,h₃,_,_,_,_,h₈,h₉⟩ := hr
  simp [B,D,G,xi,h,z,coord,h₁,h₂]
  constructor <;> linarith

theorem L₁_chart (ρ : ℝ) (f : Table ℝ) (q : Z) (w : U) :
    (L₁ ρ f).eval (1,q,w) = (entries q w).L₁ ρ f := by
  simp [L₁,affine,Gf,Fst,Gl,h,z,coord,entries,Lift.L₁,Lift.affine,
    Lift.C,Lift.D,Lift.P,Triple.eval,g,F₁,F₂]
  ring

theorem L₂_chart (ρ τ : ℝ) (f : Table ℝ) (q : Z) (w : U) :
    (L₂ ρ τ f).eval (1,q,w) = (entries q w).L₂ ρ τ f := by
  simp [L₂,affine,Fst,h,z,coord,entries,Lift.L₂,Lift.affine,
    Lift.C,Lift.D,Triple.eval,F₁]
  ring

theorem J_chart (q : Z) (w : U) : J.eval (1,q,w) = (entries q w).J₀ := by
  simp [J,xi,h,z,coord,entries,Lift.J₀,rhsH,Ustar,Vstar,Wstar,Xi]
  ring

set_option maxHeartbeats 1500000 in
theorem K₁_chart (ρ : ℝ) (f : Table ℝ) (q : Z) (w : U) :
    (K₁ ρ f).eval (1,q,w) = (entries q w).k₁ ρ f := by
  simp [K₁,Gf,Fst,Gl,uG,weighted,xi,lin,h,z,coord,entries,Lift.k₁,Lift.weighted,
    Lift.lin,Lift.uG,Xi,g,F₁,F₂]
  ring

set_option maxHeartbeats 1500000 in
theorem K₂_chart (ρ τ : ℝ) (f₁ f₂ : Table ℝ) (q : Z) (w : U) :
    (K₂ ρ τ f₁ f₂).eval (1,q,w) = (entries q w).k₂ ρ τ f₁ f₂ := by
  simp [K₂,Fst,Gl,uG,weighted,xi,lin,h,z,coord,entries,Lift.k₂,Lift.weighted,
    Lift.lin,Lift.uG,Xi,g,F₁]
  ring

/-- After the nine recovery equations, replacing the last row by the
combined row and keeping L₁ and K₁ gives the original twelve equations.
The coefficient in the original final equation is ρ/t because the
polynomials k₁ and k₂ include an extra factor of ρ. -/
theorem chart_iff (ρ τ N t d e : ℝ) (hr : 0 < ρ) (q : Z) (w : U) :
    ((entries q w).recover ∧ (L₁ ρ (tab₁ τ)).eval (1,q,w) = 0 ∧
      (K₁ ρ (tab₁ τ)).eval (1,q,w) = 0 ∧ (row ρ τ N t d e).eval (1,q,w) = 0)
    ↔ Twelve ρ τ (ρ*t⁻¹) N (entries q w) := by
  unfold Twelve
  rw [L₁_chart,K₁_chart]
  apply and_congr_right
  intro hrec
  obtain ⟨hb,hd,_⟩ := recovery_chart q w hrec
  apply and_congr_right
  intro hL
  apply and_congr_right
  intro hK
  simp only [row,Q,A, Form.add,Form.smul,L₁_chart,L₂_chart,K₁_chart,K₂_chart,J_chart,
    hb,hd,hL,hK,mul_zero,add_zero,zero_add]
  rw [mul_assoc ρ, ← mul_add, mul_eq_zero]
  rw [or_iff_right hr.ne', mul_assoc N]
  rfl

#print axioms chart_iff

/-- Eight recovery equations unaffected by the modification of G. -/
def eight (s : V) : Prop :=
  (x*x-h*x).eval s = 0 ∧ (y*y-h*y).eval s = 0 ∧
  (h*C' - (u*X + (1/2:ℝ) • xi)).eval s = 0 ∧
  (h*D' - (u*Y - (1/2:ℝ) • xi)).eval s = 0 ∧
  (h*a' - u*a).eval s = 0 ∧ (h*b' - u*b).eval s = 0 ∧
  (X*X + x*C' - (1/4:ℝ) • xi - (h*Y - (1/2:ℝ) • (u*x))).eval s = 0 ∧
  (Y*Y - x*D' - (1/4:ℝ) • xi - ((-6669/1048576:ℝ) • (h*h) +
    (165/4096:ℝ) • (h*X + (1/2:ℝ) • (u*x)) +
    (155/512:ℝ) • (h*Y - (1/2:ℝ) • (u*x)))).eval s = 0

def modified (ρ τ N t d e L : ℝ) (s : V) : Prop :=
  (G.eval s + L * clock s = 0 ∧ eight s) ∧
  (L₁ ρ (tab₁ τ)).eval s = 0 ∧ (K₁ ρ (tab₁ τ)).eval s = 0 ∧
  (row ρ τ N t d e).eval s = 0

theorem recover_iff (q : Z) (w : U) :
    (G.eval (1,q,w) = 0 ∧ eight (1,q,w)) ↔ (entries q w).recover := by
  simp [G,eight,h,z,coord,xi,sub_eq_zero,entries,Lift.recover,Nine,Xi,interp,sq]
  ring_nf
  tauto

/-- Equivalence of the modified homogeneous equations and all twelve
original chart equations when the height and the clock norm are one. -/
theorem modified_iff (ρ τ N t d e L : ℝ) (hr : 0 < ρ) (q : Z) (w : U) (hq : ‖q‖ = 1) :
    modified ρ τ N t d e L (1,q,w) ↔ Twelve ρ τ (ρ*t⁻¹) N (entries q w) := by
  have hc : clock (1,q,w) = 0 := by simp [clock,hq]
  unfold modified
  rw [hc,mul_zero,add_zero,recover_iff,chart_iff ρ τ N t d e hr q w]

theorem modified_bound (ρ τ N : ℝ) (hr : 0 < ρ) (ht : 0 ≤ τ) (ht' : τ ≤ 1/4096) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ d : ℝ in atTop, ∀ᶠ e : ℝ in atTop,
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ w : V,
      modified ρ τ N t d e L w → Bound C w ∧ (w ≠ 0 → Strict C w) := by
  filter_upwards [concrete_control ρ τ N hr ht ht'] with t h₁
  filter_upwards [h₁] with d h₂
  filter_upwards [h₂] with e h₃
  obtain ⟨C,hc,hL⟩ := h₃
  exact ⟨C,hc,hL.mono fun _ hm w hw => hm w hw.2.2.2 hw.1.1⟩

#print axioms modified_iff
#print axioms modified_bound


/-- The bounds persist under any continuous homogeneous perturbations of
the two selected rows. The remaining ten rows can change arbitrarily. -/
theorem nearby_control {P : Type} [TopologicalSpace P] (p₀ : P)
    (δF δG : P → V → ℝ)
    (hf : Continuous (fun s : P × V => δF s.1 s.2))
    (hg : Continuous (fun s : P × V => δG s.1 s.2))
    (hf2 : ∀ j, Homogeneous (δF j)) (hg2 : ∀ j, Homogeneous (δG j))
    (hf₀ : ∀ s, δF p₀ s = 0)
    (ρ τ N : ℝ) (hr : 0 < ρ) (ht : 0 ≤ τ) (ht' : τ ≤ 1/4096) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ d : ℝ in atTop, ∀ᶠ e : ℝ in atTop,
    ∃ C : ℝ, 0 < C ∧ ∃ W ∈ 𝓝 p₀, ∀ᶠ L : ℝ in atTop, ∀ j ∈ W, ∀ s : V,
      (row ρ τ N t d e).eval s + δF j s = 0 →
      G.eval s + δG j s + L * clock s = 0 →
      Bound C s ∧ (s ≠ 0 → Strict C s) := by
  filter_upwards [positive_axis ρ τ N hr ht ht'] with t h₁
  filter_upwards [h₁] with d h₂
  filter_upwards [h₂] with e h₃
  let f := row ρ τ N t d e
  apply control_at_infinity p₀ (fun j s => f.eval s + δF j s) (fun j s => G.eval s + δG j s)
    (fun _ => clock) ((f.cont.comp continuous_snd).add hf) ((G.cont.comp continuous_snd).add hg)
    (clock_cont.comp continuous_snd) _ _ (fun _ => homogeneous_clock) _ (fun _ => rfl)
  · intro j r s
    simp only [f.scale,hf2 j r s,mul_add]
  · intro j r s
    simp only [G.scale,hg2 j r s,mul_add]
  · intro w hw
    rw [hf₀, add_zero] at hw
    by_contra hn
    exact (h₃ w hn).ne' hw

#print axioms nearby_control


/-- A single choice of twelve homogeneous equations gives both the global
bounds and precisely the prescribed plane equations at unit clocks. -/
theorem construction (ρ τ N : ℝ) (hr : 0 < ρ) (hr' : ρ ≤ 1/128)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1/4096) (hN : 150 ≤ N) :
    ∃ t d e L C : ℝ, 1 ≤ t ∧ 0 < d ∧ 0 < e ∧ 0 < L ∧ 0 < C ∧
    (∀ w : V, modified ρ τ N t d e L w → Bound C w ∧ (w ≠ 0 → Strict C w)) ∧
    (∀ q : Z, ∀ w : U, ‖q‖ = 1 → (modified ρ τ N t d e L (1,q,w) ↔
      ∃ k : Quadrics.Kind, ∃ c r s : ℝ, Center c ∧
        reduced k c τ (A₁ k c r s) (A₂ k c r s) = 0 ∧
        entries q w = planeLift k c τ ρ (q 0) (q 1) r s)) := by
  obtain ⟨t,h₁,hT⟩ := ((modified_bound ρ τ N hr ht ht').and (eventually_ge_atTop 1)).exists
  obtain ⟨d,h₂,hd⟩ := (h₁.and (eventually_gt_atTop 0)).exists
  obtain ⟨e,⟨C,hc,h₃⟩,he⟩ := (h₂.and (eventually_gt_atTop 0)).exists
  obtain ⟨L,hb,hL⟩ := (h₃.and (eventually_gt_atTop 0)).exists
  refine ⟨t,d,e,L,C,hT,hd,he,hL,hc,hb,?_⟩
  intro q w hq
  rw [modified_iff ρ τ N t d e L hr q w hq]
  have hu : (entries q w).u^2 + (entries q w).v^2 = 1 := by
    simpa [Fin.sum_univ_two, hq, entries] using (EuclideanSpace.real_norm_sq_eq q).symm
  have hs : 0 ≤ ρ*t⁻¹ := mul_nonneg hr.le (inv_nonneg.mpr (zero_le_one.trans hT))
  have hs' : ρ*t⁻¹ ≤ ρ := mul_le_of_le_one_right hr.le (inv_le_one_of_one_le₀ hT)
  exact plane_classification (entries q w) ρ τ (ρ*t⁻¹) N hu ht ht' hr hr' hs hs' hN

#print axioms construction
end Starting.Concrete
