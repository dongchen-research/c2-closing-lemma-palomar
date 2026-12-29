module

public import ClosingVerification.LocalLinear

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The three elementary fiber maps act by normalized homogeneous
matrices and match exactly on the standard finite hemisphere. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology
namespace Closing.Local
open Global Angular Real

def rawBlock (q : Bool) (x : Model) : Block :=
  (1,if q then -x.1.2.2.1 else x.1.2.2.1,x.1.2.2.2,x.2)

theorem elementary_at (θ a l b : ℝ) (C : Collar) (z : Base) (i j : Bool) (x y : Model)
    (h : (Path.positive θ a l b).f 1 (rawBlock i x) = rawBlock j y) :
    (elementary θ a l b C).φ z 1 (fiberPos i x) = fiberPos j y := by
  change (Path.positive θ a l b).lift 1 (Global.unit 25 (raw i x)) = fiberPos j y
  rw [Path.lift_unit _ _ (raw_ne i x)]
  change Global.unit 25 (pack ((Path.positive θ a l b).f 1 (unpack (pack (rawBlock i x))))) =
    Global.unit 25 (pack (rawBlock j y))
  rw [unpack_pack,h]

namespace Rates
variable (s : Rates)

def pPatch := elementary π (log s.a) (log s.lam) 0
def qPatch := elementary π (log (s.a⁻¹)) (log s.lam) 0
def markPatch (r ξ ζ : ℝ) := elementary 0 (log (1+ζ)) (log s.lam) (r*(1-ξ))

theorem pPatch_eq (C : Collar) (z : Base) (x : Model) :
    (s.pPatch C).φ z 1 (fiberPos false x) = fiberPos false (s.P x) := by
  apply elementary_at
  simp only [Path.positive,Path.thenPath,Path.spin_pi]
  simp [Path.diag,Path.shift,rawBlock,P,exp_neg,exp_log s.ha,exp_log s.hl]

theorem qPatch_eq (C : Collar) (z : Base) (x : Model) :
    (s.qPatch C).φ z 1 (fiberPos true x) = fiberPos true (s.Q x) := by
  apply elementary_at
  simp only [Path.positive,Path.thenPath,Path.spin_pi]
  simp [Path.diag,Path.shift,rawBlock,Q,exp_neg,exp_log s.ha,exp_log s.hl,
    div_eq_mul_inv,mul_comm]

theorem markPatch_eq (r ξ ζ : ℝ) (hz : 0 < 1+ζ) (C : Collar) (z : Base) (x : Model) :
    (s.markPatch r ξ ζ C).φ z 1 (fiberPos true x) = fiberPos false (s.mark r ξ ζ x) := by
  apply elementary_at
  simp only [Path.positive,Path.thenPath,Path.spin_zero]
  simp [Path.diag,Path.shift,rawBlock,mark,exp_neg,exp_log hz,exp_log s.hl,sub_eq_add_neg]
  ring

#print axioms pPatch_eq
#print axioms qPatch_eq
#print axioms markPatch_eq

end Rates
end Closing.Local
