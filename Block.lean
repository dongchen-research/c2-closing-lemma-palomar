module

public import ContactDegree
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! Section 10.1. A single extra observation makes the stacked system
injective pointwise under the two separation tests. -/
noncomputable section
namespace Closing.Analytic
open Matrix Polynomial
variable {K D I R : Type*} [Field K] [Fintype D] [Fintype I]
def stack [DecidableEq D] (A : D → Matrix R I K) (l : D → I → K) :
    Matrix (Option (D × R)) (D × I) K :=
  Matrix.of fun r ji => match r with
    | none => l ji.1 ji.2
    | some r => if ji.1 = r.1 then A r.1 r.2 ji.2 else 0

theorem stack_injective [DecidableEq D] (A : D → Matrix R I K) (l : D → I → K)
    (hsep : ∀ d e, d ≠ e → Function.Injective (A d).mulVec ∨ Function.Injective (A e).mulVec)
    (hobs : ∀ d x, A d *ᵥ x = 0 → l d ⬝ᵥ x = 0 → x = 0) :
    Function.Injective (stack A l).mulVec := by
  intro u v huv
  let x := u-v
  have hx : stack A l *ᵥ x = 0 := by rw [show x = u-v from rfl,mulVec_sub,huv,sub_self]
  let z := fun d i => x (d,i)
  have ha (d : D) : A d *ᵥ z d = 0 := by
    funext r
    have h := congrFun hx (some (d,r))
    simpa [mulVec,dotProduct,stack,Fintype.sum_prod_type,ite_mul,z] using h
  have hz (d : D) (h : Function.Injective (A d).mulVec) : z d = 0 :=
    h (by rw [ha,mulVec_zero])
  apply sub_eq_zero.mp
  funext ⟨d,i⟩
  suffices z d = 0 from congrFun this i
  by_cases h : Function.Injective (A d).mulVec
  · exact hz d h
  apply hobs d _ (ha d)
  have hp : ∑ e, l e ⬝ᵥ z e = 0 := by
    simpa [stack,mulVec,dotProduct,Fintype.sum_prod_type,z] using congrFun hx none
  rw [Finset.sum_eq_single d] at hp
  · exact hp
  · intro e _ he
    rw [hz e ((hsep e d he).resolve_right h),dotProduct_zero]
  · simp

/-! Section 10.3. The same v-column for the three types kills the extra
mode. W is the image at the pure v direction after projection. -/
variable {V : Type*} [AddCommGroup V] [Module K V]
theorem no_extra_mode (W : Submodule K V)
    (b : Fin 3 → V) (k : Fin 3 → K) (q : V)
    (hq : ∀ d, q - k d • b d ∈ W)
    (h02 : ∀ a c : K, a • b 0 - c • b 2 ∈ W → a = 0 ∧ c = 0)
    (h1 : b 1 ∉ W) : k = 0 := by
  have h := W.sub_mem (hq 2) (hq 0)
  rw [sub_sub_sub_cancel_left] at h
  obtain ⟨e0,e2⟩ := h02 _ _ h
  have hh := hq 0
  rw [e0,zero_smul,sub_zero] at hh
  have hz := W.sub_mem hh (hq 1)
  rw [sub_sub_cancel] at hz
  have e1 : k 1 = 0 := by
    by_contra hne
    have hw := W.smul_mem (k 1)⁻¹ hz
    rw [inv_smul_smul₀ hne] at hw
    exact h1 hw
  funext d
  fin_cases d <;> first | exact e0 | exact e1 | exact e2

theorem split_quadratic [CharZero K] (a b c : K) :
    ∃ α β k : K, ∀ t : K,
      a + b*t + c*t^2 = (1+t^2)*β - (1-t^2)*α + k*(2*t) := by
  refine ⟨(c-a)/2,(a+c)/2,b/2,fun t => ?_⟩
  ring

#print axioms stack_injective
#print axioms no_extra_mode
#print axioms split_quadratic
end Closing.Analytic
