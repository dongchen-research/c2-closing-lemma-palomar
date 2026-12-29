module

public import Nominal
public import SmoothParams

@[expose] public section
noncomputable section
namespace C2.Transfer.Nominal
open Closing Closing.Angular
set_option maxHeartbeats 1000000
variable (τ ρ c L : ℝ) (s : Concrete.V)
theorem smooth_real (i : Test) :
    ContDiffAt ℝ 1 (fun x : Domain => (quadG (lifts x.1) (arg x.2) i).re)
      (base τ ρ c L,s) := by
  refine Complex.reCLM.contDiff.contDiffAt.comp
    (f := fun x : Domain => quadG (lifts x.1) (arg x.2) i) (base τ ρ c L,s) ?_
  change ContDiffAt ℝ 1 (fun x : Domain => ∑ j : Form, (x.1 (.pr i j):ℂ) * coord j x) _
  have h := smooth τ ρ c L s
  simp only [← Complex.ofRealCLM_apply]
  fun_prop

theorem smooth_sys : ContDiffAt ℝ 1 (Function.uncurry sys) (base τ ρ c L,s) := by
  have eq : Function.uncurry sys = bundle ∘
      (fun x : Domain => realOut (quadG (lifts x.1) (arg x.2))) :=
    funext fun x => sys_eq x.1 x.2
  rw [eq]
  exact bundle.toContinuousLinearMap.contDiff.contDiffAt.comp _
    (contDiffAt_pi.mpr fun j => smooth_real τ ρ c L s (testEquiv.symm j))

theorem smooth_spec : ContDiffAt ℝ 1 (specP c L) (base τ ρ c L) := by
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | pr r f =>
    cases r <;> simp only [specP,sel,Pi.add_apply,Pi.single_apply] <;>
      split_ifs <;> fun_prop (disch := norm_num [base])
  | _ => simp only [specP]; fun_prop

theorem smooth_initial : ContDiffAt ℝ 1 (Function.uncurry (initial c L)) (base τ ρ c L,s) := by
  let f : Domain → Domain := fun x => (specP c L x.1,x.2)
  have hf : ContDiffAt ℝ 1 f (base τ ρ c L,s) :=
    ((smooth_spec τ ρ c L).comp (f := fun p : Domain => p.1) (base τ ρ c L,s) contDiffAt_fst).prodMk contDiffAt_snd
  apply ContDiffAt.comp (f := f) (g := Function.uncurry sys) _ _ hf
  simpa only [f,specP_id] using smooth_sys τ ρ c L s
end C2.Transfer.Nominal
