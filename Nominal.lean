module

public import NomRows
public import Starting.Motion

@[expose] public section
noncomputable section
open Filter Topology
namespace C2.Transfer.Nominal
open Closing Closing.Angular

theorem same (τ ρ c L : ℝ) : sys (base τ ρ c L) = Starting.Homogeneous.system ρ τ c 150 L := by
  funext s
  rw [sys_eq]
  let a := outputAt τ ρ c L s
  change ((( (a .r1).re,(a .r2).re,(a .r3).re),((a .r4).re,(a .r5).re,(a .r6).re),
    ((a .r7).re,(a .r8).re,(a .r9).re)),(a .r10).re,(a .r11).re,(a .r12).re) =
    old τ ρ c L s
  simp only [a,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,Complex.ofReal_re]

def specP (c L : ℝ) (x : Pars) : Pars
  | .pr .r12 f => (Pi.single Form.L2 (x .nu) + Pi.single Form.xy (150*x .nu) +
    Pi.single Form.dC (x .nu) + Pi.single Form.dD (x .nu) + Pi.single Form.aux (x .nu/x .del) +
    Pi.single Form.K2 c : Form → ℝ) f
  | .pr r f => sel (x .nu) c L r f
  | i => x i

theorem specP_id (τ ρ c L : ℝ) : specP c L (base τ ρ c L) = base τ ρ c L := by
  funext i
  cases i with
  | pr r f =>
    cases r <;> try rfl
    simp only [specP,base,sel,show ρ/(1/2) = 2 * ρ by ring]
  | _ => rfl

def initial (c L : ℝ) (x : Pars) := sys (specP c L x)
end C2.Transfer.Nominal
