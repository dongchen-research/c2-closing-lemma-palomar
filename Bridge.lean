module

public import Generic
public import Conic
public import Section10Coefficients

@[expose] public section
/-! Relate the generic-index system to the ordered 12×22 projection
and the clock-linear forms used on the conic. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic Closing.Analytic.Polar

def testEquiv : Test ≃ Fin 12 where
  toFun
    | .r1 => 0
    | .r2 => 1
    | .r3 => 2
    | .r4 => 3
    | .r5 => 4
    | .r6 => 5
    | .r7 => 6
    | .r8 => 7
    | .r9 => 8
    | .r10 => 9
    | .r11 => 10
    | .r12 => 11
  invFun := ![.r1,.r2,.r3,.r4,.r5,.r6,.r7,.r8,.r9,.r10,.r11,.r12]
  left_inv := by intro i; cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def formEquiv : Form ≃ Fin 22 where
  toFun
    | .x => 0
    | .y => 1
    | .Z => 2
    | .TC => 3
    | .TD => 4
    | .TA => 5
    | .TB => 6
    | .X => 7
    | .Y => 8
    | .dC => 9
    | .dD => 10
    | .aux => 11
    | .L1 => 12
    | .L2 => 13
    | .K1 => 14
    | .K2 => 15
    | .clock => 16
    | .xy => 17
    | .mina => 18
    | .minb => 19
    | .minc => 20
    | .last => 21
  invFun := ![.x,.y,.Z,.TC,.TD,.TA,.TB,.X,.Y,.dC,.dD,.aux,.L1,.L2,.K1,.K2,.clock,.xy,.mina,.minb,.minc,.last]
  left_inv := by intro i; cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl


def matrixP (p : Tuple) : Matrix (Fin 12) (Fin 22) ℂ :=
  Matrix.of fun i j => p (.pr (testEquiv.symm i) (formEquiv.symm j))

theorem matrixP_entry (p : Tuple) (r : Test) (i : Form) :
    matrixP p (testEquiv r) (formEquiv i) = p (.pr r i) := by simp [matrixP]

theorem coords_entry (a : Result ℂ) (i : Form) :
    coords22 a (formEquiv i) = entry a i := by
  cases i <;> rfl

theorem project_eq (p : Tuple) (r : Test) (a : Result ℂ) :
    project p r a = project12 (matrixP p) a (testEquiv r) := by
  change (∑ i : Form, p (.pr r i)*entry a i) =
    ∑ i : Fin 22, matrixP p (testEquiv r) i * coords22 a i
  apply Fintype.sum_equiv formEquiv
  intro i
  rw [matrixP_entry,coords_entry]

theorem project_symm (p : Tuple) (r : Fin 12) (a : Result ℂ) :
    project p (testEquiv.symm r) a = project12 (matrixP p) a r := by
  rw [project_eq,Equiv.apply_symm_apply]

def signalV₀ (J : Test → Vec) (r : Fin 12) := 2*J (testEquiv.symm r) .v
def signalV₁ (J : Test → Vec) (r : Fin 12) := 2*J (testEquiv.symm r) .Z

def signal3 (p : Tuple) (J : Test → Vec) (d : ContactId) (r : Fin 12) : Lin3 ℂ :=
  let q := contact p d.1 d.2
  let j := asJ (J (testEquiv.symm r))
  ⟨2*dot j (liftV q 1 0 0), 2*dot j (liftV q 0 1 0),
    signalV₀ J r+(q.c+q.d)*signalV₁ J r⟩

theorem signal3_at (p : Tuple) (J : Test → Vec) (d : ContactId) (r : Fin 12)
    (h u v : ℂ) :
    (signal3 p J d r).at3 h u v =
      2*dot (asJ (J (testEquiv.symm r))) (liftV (contact p d.1 d.2) h u v) := by
  unfold signal3
  generalize contact p d.1 d.2 = q
  simp only [Lin3.at3,dot,asJ,signalV₀,signalV₁,liftV,zero_mul,mul_zero,one_mul,mul_one,
    add_zero,zero_add,sub_zero]
  ring

theorem signal3_v (p : Tuple) (J : Test → Vec) (d : ContactId) :
    (fun r => (signal3 p J d r).v) =
      signalV₀ J + ((contact p d.1 d.2).c+(contact p d.1 d.2).d) • signalV₁ J := rfl

theorem signal3_label (p : Tuple) (J : Test → Vec) (l m : Label) (e : Digit) :
    (fun r => (signal3 p J (l,e) r).v) = (fun r => (signal3 p J (m,e) r).v) := rfl

def fromLift (a : Lift ℂ) : Vec
  | .h | .u | .v => 0
  | .x => a.x
  | .y => a.y
  | .X => a.X
  | .Y => a.Y
  | .A => a.a
  | .B => a.b
  | .R => a.R
  | .Z => a.Z
  | .TC => a.C
  | .TD => a.D
  | .TA => a.l
  | .TB => a.n
  | .TP => a.T

theorem fromLift_inverse (a : Lift ℂ) : liftD (fromLift a) = a := rfl

def asData (J : Test → Vec) (x : ContactId → Lift ℂ) (a b : Four ℂ) : Data
  | .var l e s => fromLift (x (l,e)) s
  | .J r s => J r s
  | .aff i false => scalar a i
  | .aff i true => scalar b i

theorem scalar_affine (a b : Four ℂ) (m : ℂ) (i : Part) :
    scalar (a + m • b) i = scalar a i + m * scalar b i := by cases i <;> rfl

theorem translation_of_rows {p : Tuple} (hp : AlgebraicIndependent ℚ p)
    (J : Test → Vec) (x : ContactId → Lift ℂ) (a b : Four ℂ)
    (ha : ∀ l e, four (p .del) (a₁ p) (a₂ p) ((contact p l e).c+(contact p l e).d)
      (x (l,e)) = a + ((contact p l e).c+(contact p l e).d) • b)
    (hj : ∀ l e r h u v, 2*dot (asJ (J r)) (liftV (contact p l e) h u v) =
      project p r (derivative (contact p l e) (gRow p) (fRow p) (gBase p) (fBase p)
        (a₀ p) (a₁ p) (a₂ p) h u v (x (l,e)))) :
    ∃ w : Vec, (∀ c, w (clk c) = 0) ∧ ∀ r input,
      dot (asJ (J r)) input = project p r (allD p w input)/2 := by
  have hs : Solution p (asData J x a b) := by
    constructor
    · intro l e c; cases c <;> rfl
    · intro l e i
      apply sub_eq_zero.mpr
      exact (congrArg (fun t => scalar t i) (ha l e)).trans (scalar_affine a b _ i)
    · intro l e r h u v
      exact sub_eq_zero.mpr (hj l e r h u v)
  exact ⟨dv (asData J x a b) .o .a, hs.clocks .o .a, (generic_translation hp hs).2⟩

#print axioms project_eq
#print axioms signal3_at
#print axioms translation_of_rows
end C2.Transfer

