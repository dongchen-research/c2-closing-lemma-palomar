module

public import Section10Clock

@[expose] public section
namespace Closing.Analytic.Polar
variable {L : Type*} [Field L]
variable (p : Contact L) (g f : Row L) (b c : Base L)

set_option maxHeartbeats 6500000 in
/-- Directional linearity of the 22 polarized equations at arbitrary clocks. -/
theorem derivative_mix (a₀ a₁ a₂ h u v : L) (x y : Lift L) (t : L) :
    derivative p g f b c a₀ a₁ a₂ h u v (mix x y t) =
    derivative p g f b c a₀ a₁ a₂ h u v x + t • derivative p g f b c a₀ a₁ a₂ h u v y := by
  dsimp only [derivative,output,diff,line,mix,aux,Wa,V,Xi,fullL₁,fullL₂,fullK₁,fullK₂,
    formL,formK,formW,baseL,baseK,baseW,Row.A,Row.F]
  simp only [Prod.mk_add_mk,Prod.smul_mk,Prod.mk.injEq,smul_eq_mul,
    one_mul,neg_mul,div_eq_mul_inv]
  repeat' apply And.intro
  all_goals ring

#print axioms derivative_mix
end Closing.Analytic.Polar
