module

public import MovingMatch
public import ClosingVerification.Switch
public import RealBuild
public import Origin

@[expose] public section
/-! The angular rows formed on the real plane sections satisfy exactly the
complex observation equations from Section 10. Consequently Section 10
provides the required rigidity for the dynamical switch. -/
noncomputable section
namespace C2.Transfer.Nominal
open Closing Closing.Angular C2.Compatibility.Special
set_option linter.concreteInstances false
variable [des : Design]

theorem target_observation {p : Tuple} {g δ τ ρ : ℝ} (H : Matching p g δ τ ρ)
    (d : ContactId) (a : U) :
    (Sample.target (labelEquiv d.1) a : ℂ) = observation p d (liftD (vertical a)) := by
  have h₁ : c₁ p = ((DigitsReal.digit 1 : ℝ) : ℂ) := by
    rw [c₁,lengthC,H.digits,H.digits,H.digits,DigitsReal.digit_formula]
    push_cast
    rfl
  have h₂ : c₂ p = ((DigitsReal.digit 2 : ℝ) : ℂ) := by
    rw [c₂,lengthC,H.digits,H.digits,H.digits,DigitsReal.digit_formula]
    push_cast
    rfl
  have hp (l : Label) :
      pInv (p .lam) l = ((DigitsReal.width (labelEquiv l).succ : ℝ) : ℂ)⁻¹ := by
    rw [H.lam]
    cases l <;> simp [pInv,DigitsReal.width,labelEquiv,Fin.succ]
  have hq (l : Label) :
      qInv (p .lam) l = ((DigitsReal.width (labelEquiv l).castSucc : ℝ) : ℂ)⁻¹ := by
    rw [H.lam]
    cases l <;> simp [qInv,DigitsReal.width,labelEquiv,Fin.castSucc]
  change _ = obsC p d 0 * (a 0 : ℂ) + obsC p d 1 * (a 1 : ℂ)
  simp only [Sample.target,LinearMap.coe_mk,AddHom.coe_mk,obsC,obsForm,
    ite_true,ite_eq_right (by decide : (1 : Fin 11) ≠ 0),h₁,h₂,hp,hq,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_one,div_eq_mul_inv,Complex.ofReal_inv]
  ring

variable {x : Pars} {Δ : ℝ}

theorem switch_of_geometric
    (H : Matching (lifts x) (x .g) (x .del) (x .tau) (x .nu))
    (hp : AlgebraicIndependent ℚ (lifts x))
    (hg : @Geometric des (ExplicitOval.data (x .g) (x .del)) Δ (x .tau) (x .nu) (sys x))
    (ht : 0 < x .tau) (hr : 0 < x .nu) :
    Nonempty (@Switch.Data des (ExplicitOval.data (x .g) (x .del)) Δ) := by
  let fig : OvalData := ExplicitOval.data (x .g) (x .del)
  let B := realPolar (lifts x)
  have hs : ∀ a b, B a b = B b a := realPolar_symmetric (lifts x)
  have ha : Geometric Δ (x .tau) (x .nu) (Sample.inCoordinates B bundle) := hg
  apply Switch.of_rigidity ht hr B bundle ha hs
  let D := Sample.solved ha hs
  have hcond := Sample.contact_conditions ha hs
  have hc : D.Contacts := (Sample.data (x .tau) (x .nu) B).contacts hcond
  have hreal : Realization (lifts x) D := by
    refine ⟨H.real,rfl,?_,target_observation H,hcond.rank,hc.row,des.w_ne,hc.sum_w⟩
    intro d z
    have he : D.A (labelEquiv d.1) (digitEquiv d.2) z =
        atPoint (lifts x) (labelEquiv d.1) (digitEquiv d.2) z :=
      (H.atPoint_eq (labelEquiv d.1,digitEquiv d.2) z).symm
    rw [he]
    exact embed_atPoint _ H.real d z
  exact hreal.rigidity hp

#print axioms target_observation
#print axioms switch_of_geometric
end C2.Transfer.Nominal
