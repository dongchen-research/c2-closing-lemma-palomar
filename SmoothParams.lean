module

public import Origin

@[expose] public section
noncomputable section
namespace C2.Transfer.Nominal
open Closing Closing.Angular Closing.Analytic.Polar
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
abbrev Domain := Pars × Concrete.V

def arg (s : Concrete.V) := embed (Sample.inputs s)
def coord (i : Form) (x : Domain) := entry (inputQuadrics (lifts x.1) (arg x.2)) i
theorem smootharg (x : Domain) (i : Compatibility.Special.Slot) :
    ContDiffAt ℝ 1 (fun y : Domain => arg y.2 i) x := by
  cases i <;> simp only [arg,embed,writeSlots,← Complex.ofRealCLM_apply] <;> fun_prop

theorem smooth (τ ρ c L : ℝ) (s : Concrete.V) (i : Form) :
    ContDiffAt ℝ 1 (coord i) (base τ ρ c L,s) := by
  have ha := smootharg (base τ ρ c L,s)
  have hb (i : Param) : ContDiffAt ℝ 1 (fun x : Domain => Complex.ofRealCLM (x.1 i)) (base τ ρ c L,s) := by fun_prop
  have hdel : ContDiffAt ℝ 1 (fun x : Domain => (Complex.ofRealCLM (x.1 .del))⁻¹) (base τ ρ c L,s) :=
    (hb .del).inv (by norm_num [base,Complex.ofRealCLM_apply])
  unfold coord
  cases i <;> simp only [inputQuadrics,entry,forms,output,liftD,contact,gRow,fRow,gBase,fBase,
    baseRow,a₀,a₁,a₂,digit,piD,center,yrow,Xi,aux,Wa,Closing.Analytic.Polar.V,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formW,formK,baseL,baseK,baseW,Row.A,Row.F,Row.m,lifts,← Complex.ofRealCLM_apply,div_eq_mul_inv] <;>
    fun_prop (disch := norm_num [base, Complex.ofRealCLM_apply])
end C2.Transfer.Nominal
