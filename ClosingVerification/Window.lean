module

public import ClosingVerification.FiniteTest
public import ClosingVerification.DigitsReal
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section
/-! Both functionals kill the affine terms. Only the first kills the
quartic column. The second reads three times the left endpoint. -/
noncomputable section
namespace Closing.Window
variable [des : Design]
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open DigitsReal Rotation Phase Filter Topology
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

def ratio : ℝ := 3 * digit 1 / (digit 2 - digit 1)
theorem ratio_pos : 0 < ratio := by
  exact div_pos (by linarith [digit_one]) (by linarith [digit_one,digit_two])

def second : V →ₗ[ℝ] ℝ where
  toFun x := 3*(x 0-x 1) + ratio*(x 2-x 1)
  map_add' x y := by simp; ring
  map_smul' a x := by simp; ring

def aff (a b : ℝ) : V := fun i => a + b * digit i

theorem second_aff (a b : ℝ) : second (aff a b) = 0 := by
  have hn : digit 2 - digit 1 ≠ 0 := by linarith [digit_one,digit_two]
  simp only [second,LinearMap.coe_mk,AddHom.coe_mk,aff,digit_zero,ratio]
  field_simp
  ring

theorem second_pos : 0 < second kappa := by
  change 0 < 3*(kappa 0-kappa 1) + ratio*(kappa 2-kappa 1)
  exact add_pos (by linarith [kappa_zero,kappa_one])
    (mul_pos ratio_pos (by linarith [kappa_one,kappa_two]))

theorem row_aff (a b : ℝ) : row (aff a b) = 0 := by
  have h : ∀ j, row (columns j) = 0 := fun j => row_zero (Submodule.subset_span ⟨j,rfl⟩)
  have he : aff a b = a • columns 0 + b • columns 1 := by
    funext i
    simp [aff,columns]
  rw [he,map_add,map_smul,map_smul,h,h,smul_zero,smul_zero,add_zero]

theorem row_kappa : row kappa = 0 :=
  row_zero (Submodule.subset_span ⟨2,rfl⟩)

def signal (u v : ℝ) := des.w 0 * v - des.w 3 * u

theorem signal_zero {u : ℝ} (h : signal u 0 = 0) : u = 0 := by
  simp only [signal,mul_zero,zero_sub,neg_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (des.w_ne 3)

def displacement (u v : ℝ) (t : V) : V := fun i =>
  (u-v) + (if i = 0 then v else 0) - (if i = 3 then u else 0) +
    width i * (t i - if i = 0 then 0 else t (i-1))

theorem row_disp (u v : ℝ) : row (displacement u v 0) = signal u v := by
  have h := row_aff (u-v) 0
  norm_num [row,displacement,signal]
  norm_num [row,aff] at h
  linarith only [h]

theorem second_disp (u v : ℝ) : second (displacement u v 0) = 3*v := by
  norm_num [second,displacement]

variable {M J : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup J] [NormedSpace ℝ J]

abbrev Jet (M J : Type) := M × J × ℝ
abbrev Record (M J : Type) := (Direction × Jet M J × ℝ × ℝ) × V × ℝ × V
abbrev Tape (M J : Type) := ℕ → Record M J
abbrev Rates := ℝ × ℝ × ℝ

def z (x : Record M J) := x.1.1
def jet (x : Record M J) := x.1.2.1
def U (x : Record M J) := x.1.2.2.1
def W (x : Record M J) := x.1.2.2.2
def T (x : Record M J) := x.2.1
def H (x : Record M J) := x.2.2.1
def err (x : Record M J) := x.2.2.2
def S (x : Record M J) := signal (U x) (W x)
def disp (x : Record M J) := displacement (U x) (W x) (T x)
def mass (x : Record M J) : ℝ :=
  max (‖(jet x).1‖ + ‖(jet x).2.1‖ + |(jet x).2.2|) (|U x| + |W x|)

/-- The signed, unweighted, four-component first variation. -/
structure Variation (M J : Type) [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup J] [NormedSpace ℝ J] where
  A : Response M J Direction
  output : Direction → Jet M J → V
  cont : Continuous fun p : Direction × Jet M J => output p.1 p.2
  zero : ∀ a, output a 0 = 0
  weight : ∀ a x, row (output a x) =
    A.constant a x.1 + A.linear a x.2.1 + x.2.2 * A.radial a

variable (F : Variation M J)

/-- x is one level earlier than y. The scale is ϑ = r^(1/4). -/
def Prior (C : ℝ) (p : Rates) (x y : Record M J) : Prop :=
  z x = z y - (p.2.2 : Direction) ∧
  (jet x).1 = p.2.1 ^ 2 • (jet y).1 ∧
  (jet x).2.1 = (-p.2.1) • (jet y).2.1 ∧
  |(jet x).2.2 - (jet y).2.2| ≤ C*p.1 ∧
  U x = -p.2.1 * U y ∧ W x = -p.2.1 * W y

def diff (x y : Record M J) : V := disp y - F.output (z x) (jet x) - err x

/-- H absorbs 1/τ. The sign is retained separately in the limit. -/
def Projected (C s : ℝ) (x y : Record M J) : Prop :=
  ‖T x‖ ^ 4 ≤ C * (H x + s) ∧
  ‖err x‖ ≤ C * (‖T x‖ ^ 5 + s) ∧
  row (diff F x y) = 0 ∧
  s * second (diff F x y) = H x * second kappa ∧
  0 ≤ second (diff F x y)

theorem project {C s a b : ℝ} {x y : Record M J}
    (hs : 0 < s) (hh : 0 ≤ H x)
    (ht : ‖T x‖ ^ 4 ≤ C * (H x + s))
    (he : ‖err x‖ ≤ C * (‖T x‖ ^ 5 + s))
    (hexp : s • disp y = aff a b + H x • kappa +
      s • F.output (z x) (jet x) + s • err x) :
    Projected F C s x y := by
  have h : s • diff F x y = aff a b + H x • kappa := by
    rw [diff,smul_sub,smul_sub,hexp,sub_right_comm,add_sub_cancel_right,add_sub_cancel_right]
  have hw := congrArg row h
  have hp := congrArg second h
  rw [map_smul,map_add,map_smul,second_aff,zero_add,smul_eq_mul,smul_eq_mul] at hp
  rw [map_smul,map_add,map_smul,row_aff,row_kappa,smul_zero,zero_add,smul_eq_mul] at hw
  exact ⟨ht,he,(mul_eq_zero.mp hw).resolve_left hs.ne',hp,
    nonneg_of_mul_nonneg_right (hp.symm ▸ mul_nonneg hh second_pos.le) hs⟩

#print axioms project
end Closing.Window

