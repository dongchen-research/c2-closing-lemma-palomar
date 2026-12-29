module

public import RealBridge

@[expose] public section
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Angular

namespace Realization
variable {p : Tuple} {D : System} (H : Realization p D)
include H

theorem target_value (l : Label) (e : Digit) (z : Direction) :
    (D.target (labelEquiv l) (D.contact (labelEquiv l) (digitEquiv e) z) : ℂ) =
    observation p (l,.a) (liftD (contactPoint p (l,.a) (z.val 0) (z.val 1))) := by
  rw [H.target (l,e)]
  change observation p (l,e) (liftD (embed (D.A (labelEquiv l) (digitEquiv e) z))) = _
  rw [H.points (l,e) z]
  rfl

theorem contacts (hp : AlgebraicIndependent ℚ p) : D.Contacts := by
  refine ⟨H.weight_sum,?_,H.solve,?_⟩
  · intro i j z
    obtain ⟨l,rfl⟩ := labelEquiv.surjective i
    obtain ⟨e,rfl⟩ := digitEquiv.surjective j
    rw [realPolar_G p D H.polar,H.points (l,e),contact_zeros p hp (l,e) _ _ z.property]
    funext r; rfl
  · intro i j z
    obtain ⟨l,rfl⟩ := labelEquiv.surjective i
    obtain ⟨e,rfl⟩ := digitEquiv.surjective j
    exact Complex.ofReal_injective ((H.target_value l e z).trans (H.target_value l .a z).symm)

theorem no_axis (hc : ClockExclusion p) : D.NoAxis := by
  intro h a he
  let x : V := (h,0,a)
  have hz : embed x = 0 := by
    apply hc _ (fun i => congrFun (embed_star x) i)
    · exact Complex.ofReal_zero
    · exact Complex.ofReal_zero
    have eq : D.B x x = 0 := (D.G_zero_iff x).mp he
    have e := realPolar_embed p H.real x x
    rw [←H.polar,eq] at e
    funext i
    have hi := congrFun e i
    rw [diffG_double,embedOut,Pi.zero_apply,Complex.ofReal_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left (by norm_num)
  have h0 : x = 0 := by
    rw [←realInput_embed x,hz]
    exact map_zero readSlots
  exact ⟨congrArg Prod.fst h0,congrArg (fun y : V => y.2.2) h0⟩

end Realization
#print axioms Realization.contacts
#print axioms Realization.no_axis
end C2.Transfer
