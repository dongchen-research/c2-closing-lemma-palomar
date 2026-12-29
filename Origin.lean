module

public import RealPolar
public import ClosingVerification.PolarBase

@[expose] public section
noncomputable section
namespace C2.Transfer.Nominal
open Closing Closing.Angular C2.Compatibility.Special
abbrev Pars := Param → ℝ
def lifts (x : Pars) : Tuple := fun i => x i
def bundle : Sample.OutputEquiv := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun y => (((y 0,y 1,y 2),(y 3,y 4,y 5),(y 6,y 7,y 8)),y 9,y 10,y 11)
    invFun := fun y => ![y.1.1.1,y.1.1.2.1,y.1.1.2.2,y.1.2.1.1,y.1.2.1.2.1,
      y.1.2.1.2.2,y.1.2.2.1,y.1.2.2.2.1,y.1.2.2.2.2,y.2.1,y.2.2.1,y.2.2.2]
    left_inv := by intro y; funext i; fin_cases i <;> rfl
    right_inv := by intro y; rfl
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
def sys (x : Pars) := Sample.inCoordinates (realPolar (lifts x)) bundle
theorem sys_eq (x : Pars) (s : Concrete.V) :
    sys x s = bundle (realOut (quadG (lifts x) (embed (Sample.inputs s)))) := by
  apply congrArg bundle
  funext i
  change (2:ℝ)⁻¹ * (diffG (lifts x) (embed (Sample.inputs s)) (embed (Sample.inputs s)) (testEquiv.symm i)).re = _
  simp [realOut,diffG_double]
def sel (ρ c L : ℝ) : Test → Form → ℝ
  | .r1 => Pi.single .x 1
  | .r2 => Pi.single .y 1
  | .r3 => Pi.single .Z 1 + Pi.single .clock L
  | .r4 => Pi.single .TC 1
  | .r5 => Pi.single .TD 1
  | .r6 => Pi.single .TA 1
  | .r7 => Pi.single .TB 1
  | .r8 => Pi.single .X 1
  | .r9 => Pi.single .Y 1
  | .r10 => Pi.single .L1 1
  | .r11 => Pi.single .K1 1
  | .r12 => Pi.single .L2 ρ + Pi.single .xy (150*ρ) + Pi.single .dC ρ +
    Pi.single .dD ρ + Pi.single .aux (2*ρ) + Pi.single .K2 c
def base (τ ρ c L : ℝ) : Pars
  | .c₀ => -13/32
  | .c₁ => -9/32
  | .c₂ => 3/32
  | .lam => 101/102
  | .g => 17/16
  | .tau => τ
  | .del => 1/2
  | .nu => ρ
  | .pr r f => sel ρ c L r f
end C2.Transfer.Nominal
