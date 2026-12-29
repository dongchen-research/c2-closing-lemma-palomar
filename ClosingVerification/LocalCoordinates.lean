module

public import ClosingVerification.Bridge
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.FunProp

@[expose] public section
/-! The physical change of variables in Section 2. The inverse below uses
the two-by-two matrix for x and y. It is regular even at r = 0. -/
noncomputable section
open scoped Manifold ContDiff
namespace Closing.Local
open Angular

abbrev Rest := Fin 11 → ℝ
abbrev Physical := ℝ × Clock × ℝ × Y

def cons {n : ℕ} (s : ℝ) (z : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) s z
def tail {n : ℕ} (x : Fin (n+1) → ℝ) : Fin n → ℝ := fun i => x i.succ
@[simp] theorem cons_head {n} (s : ℝ) (z : Fin n → ℝ) : cons s z 0 = s := rfl
@[simp] theorem cons_succ {n} (s : ℝ) (z : Fin n → ℝ) (i : Fin n) : cons s z i.succ = z i :=
  Fin.cons_succ _ _ _
@[simp] theorem tail_cons {n} (s : ℝ) (z : Fin n → ℝ) : tail (cons s z) = z := by
  funext i
  exact cons_succ _ _ _
@[simp] theorem cons_tail {n} (z : Fin (n+1) → ℝ) : cons (z 0) (tail z) = z := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact cons_succ _ _ _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem smooth_cons {f : E → ℝ} {v : E → Fin n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun p => cons (f p) (v p) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact hf
  | succ i => simpa only [cons_succ] using contDiff_pi.mp hv i

theorem smooth_tail {v : E → Fin (n+1) → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun p => tail (v p) :=
  contDiff_pi.mpr (fun i => contDiff_pi.mp hv i.succ)

variable [des : Design]
open DigitsReal (digit width)
open Quadrics (lam mid)
def X₀ (p : V) := digit 1*p.2.2 0 + digit 2*p.2.2 1
def Y₀ (p : V) := digit 1*p.1 + (digit 2-digit 1)*p.2.2 0 + (1-digit 1)*p.2.2 1
def X₁ (p : V) := Quadrics.M₁ (p.2.2 4) (p.2.2 5) +
    mid * (p.1+(lam-1)*(p.2.2 0+p.2.2 1))
def Y₁ (p : V) := Quadrics.M₂ (p.2.2 4) (p.2.2 5) +
    mid * (lam*p.1-(lam-1)*p.2.2 1)

def physical (r : ℝ) (p : V) : Physical :=
  (p.1,p.2.1,p.1-(1-r)*(X₀ p+r*X₁ p),
    cons ((1-r)*(Y₀ p+r*Y₁ p)) (tail (tail p.2.2)))

def a (r : ℝ) := digit 1 + r*mid*(lam-1)
def b (r : ℝ) := digit 2 + r*mid*(lam-1)
def c : ℝ := digit 2-digit 1
def d (r : ℝ) := 1-digit 1 - r*mid*(lam-1)
def det (r : ℝ) := a r*d r - b r*c

theorem determinant_neg {r : ℝ} (_hr : r ≤ 1/2) : det r < 0 := by
  have hx := DigitsReal.digit_one
  have hy := DigitsReal.digit_two
  have hgap : 1/3 < digit 2 - digit 1 := by linarith
  have hk : 0 < digit 2 - digit 1 := by linarith
  unfold det a b c d
  nlinarith [sq_nonneg (2*(r*mid*(lam-1)) - (1-digit 1-digit 2)),
    mul_self_le_mul_self (by linarith : (0:ℝ) ≤ 1/3) hgap.le,
    mul_self_le_mul_self (by linarith : (0:ℝ) ≤ 37/100)
      (by linarith : 37/100 ≤ 1/2-digit 1),
    mul_self_le_mul_self (by linarith : (0:ℝ) ≤ 37/100) (by linarith : 37/100 ≤ digit 2-digit 1),
    mul_self_le_mul_self (by linarith : (0:ℝ) ≤ 1-digit 1-digit 2)
      (by linarith : 1-digit 1-digit 2 ≤ 38/100)]

def restX (h : ℝ) (w : Rest) := Quadrics.M₁ (w 2) (w 3) + mid*h
def restY (h : ℝ) (w : Rest) := Quadrics.M₂ (w 2) (w 3) + mid*(lam*h)

def solve (r u v : ℝ) : ℝ × ℝ :=
  ((d r*u - b r*v)/det r, (a r*v - c*u)/det r)

def inverse (r : ℝ) (p : Physical) : V :=
  let w := tail p.2.2.2
  let u := (p.1-p.2.2.1)/(1-r) - r*restX p.1 w
  let v := p.2.2.2 0/(1-r) - r*restY p.1 w - digit 1*p.1
  let s := solve r u v
  (p.1,p.2.1,cons s.1 (cons s.2 w))

theorem encode (r h x y : ℝ) (z : Clock) (w : Rest) :
    physical r (h,z,cons x (cons y w)) =
    (h,z,h-(1-r)*(a r*x+b r*y+r*restX h w),
      cons ((1-r)*(c*x+d r*y+digit 1*h+r*restY h w)) w) := by
  dsimp only [physical,X₀,X₁,Y₀,Y₁,restX,restY,a,b,c,d]
  simp only [tail_cons,cons_head,show (1:Fin 13) = (0:Fin 12).succ by rfl,
    show (4:Fin 13) = (2:Fin 11).succ.succ by rfl,
    show (5:Fin 13) = (3:Fin 11).succ.succ by rfl,cons_succ]
  congr 3 <;> ring_nf

theorem solve_left {r : ℝ} (hr : r ≤ 1/2) (x y : ℝ) :
    solve r (a r*x+b r*y) (c*x+d r*y) = (x,y) := by
  have hd := (determinant_neg hr).ne
  apply Prod.ext <;> simp only [solve] <;> field_simp <;> unfold det <;> ring

theorem solve_right {r : ℝ} (hr : r ≤ 1/2) (u v : ℝ) :
    a r*(solve r u v).1 + b r*(solve r u v).2 = u ∧
    c*(solve r u v).1 + d r*(solve r u v).2 = v := by
  have hd := (determinant_neg hr).ne
  constructor <;> simp only [solve] <;> field_simp <;> unfold det <;> ring

theorem inverse_physical {r : ℝ} (hr : r ≤ 1/2) : Function.LeftInverse (inverse r) (physical r) := by
  rintro ⟨h,z,w⟩
  have hd : 1-r ≠ 0 := by linarith
  have expand (x y : ℝ) (v : Rest) :
      inverse r (physical r (h,z,cons x (cons y v))) = (h,z,cons x (cons y v)) := by
    rw [encode]
    simp only [inverse,tail_cons,cons_head,sub_sub_cancel,mul_div_cancel_left₀ _ hd,add_sub_cancel_right,
      solve_left hr]
  simpa only [cons_tail] using expand (w 0) (tail w 0) (tail (tail w))

theorem physical_inverse {r : ℝ} (hr : r ≤ 1/2) : Function.RightInverse (inverse r) (physical r) := by
  rintro ⟨h,z,t,W⟩
  have hd : 1-r ≠ 0 := by linarith
  have expand (u v : ℝ) (w : Rest) :
      physical r (h,z,cons (solve r u v).1 (cons (solve r u v).2 w)) =
      (h,z,h-(1-r)*(u+r*restX h w),cons ((1-r)*(v+digit 1*h+r*restY h w)) w) := by
    rw [encode,(solve_right hr u v).1,(solve_right hr u v).2]
  simp only [inverse,expand,sub_add_cancel,mul_div_cancel₀ _ hd,sub_sub_cancel,cons_tail]

theorem smooth_physical (r : ℝ) : ContDiff ℝ ∞ (physical r) := by
  unfold physical
  refine ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (by fun_prop) (ContDiff.prodMk ?_
    (smooth_cons ?_ (smooth_tail (smooth_tail (by fun_prop))))))
  all_goals
    simp only [X₀,X₁,Y₀,Y₁,Quadrics.M₁,Quadrics.M₂]
    fun_prop

theorem smooth_inverse (r : ℝ) : ContDiff ℝ ∞ (inverse r) := by
  unfold inverse
  dsimp only
  refine ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (by fun_prop)
    (smooth_cons ?_ (smooth_cons ?_ (smooth_tail (by fun_prop)))))
  all_goals
    simp only [solve,restX,restY,Quadrics.M₁,Quadrics.M₂,tail,div_eq_mul_inv]
    fun_prop

def coordinates {r : ℝ} (hr : r ≤ 1/2) : V ≃ₘ[ℝ] Physical :=
  ⟨⟨physical r,inverse r,inverse_physical hr,physical_inverse hr⟩,
    contMDiff_iff_contDiff.mpr (smooth_physical r),
    contMDiff_iff_contDiff.mpr (smooth_inverse r)⟩

#print axioms coordinates
end Closing.Local

