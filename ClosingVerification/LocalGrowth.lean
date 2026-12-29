module

public import ClosingVerification.LocalEstimates

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Growth of the physical polynomial in the last thirteen coordinates.
All estimates are uniform on the closed parameter interval [0,1/2]. -/
noncomputable section
namespace Closing.Local
open Angular Set Metric

private theorem cons_scale {n} (t u : ℝ) (w : Fin n → ℝ) :
    t • cons u w = cons (t*u) (t • w) := by
  funext i
  cases i using Fin.cases <;> simp

private theorem cons_sum {n} (u v : ℝ) (w z : Fin n → ℝ) :
    cons u w + cons v z = cons (u+v) (w+z) := by
  funext i
  cases i using Fin.cases <;> simp

theorem inv_scale (r t : ℝ) (p : Physical) : inverse r (t • p) = t • inverse r p := by
  simp only [inverse,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,cons_scale,smul_eq_mul,
    solve,restX,restY,Quadrics.M₁,Quadrics.M₂,tail,Pi.smul_apply]
  congr 3 <;> ring_nf; rfl

theorem inv_sum (r : ℝ) (p q : Physical) : inverse r (p + q) = inverse r p + inverse r q := by
  simp only [inverse,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,cons_sum,
    solve,restX,restY,Quadrics.M₁,Quadrics.M₂,tail,Pi.add_apply]
  congr 3 <;> ring_nf; rfl

theorem Gph_smul (B : Sample.Polar) (r c : ℝ) (p : Physical) :
    Gph B r (c • p) = (c^2) • Gph B r p := by
  simp only [Gph,inv_scale,map_smul,LinearMap.smul_apply,smul_smul,sq]
  rw [mul_comm]

#print axioms Gph_smul
end Closing.Local

