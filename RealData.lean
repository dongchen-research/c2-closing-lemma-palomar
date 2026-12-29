module

public import RealContacts

@[expose] public section
/-! Explicit real data of the lifted angular system. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Angular
open Closing.Analytic.Polar (Lift tangent concrete_kernel_finite)

def atPoint (p : Tuple) (i : Fin 3) (j : Fin 4) (z : Direction) : V :=
  (1,z.val,(realInput (contactPoint p (labelEquiv.symm i,digitEquiv.symm j)
    (z.val 0) (z.val 1))).2.2)

theorem contactPoint_real (p : Tuple) (hp : ∀ i, star (p i) = p i)
    (d : ContactId) (u v : ℝ) (i : Slot) :
    star (contactPoint p d u v i) = contactPoint p d u v i := by
  have hd (e : Digit) : star (digit p e) = digit p e := by
    cases e <;> simp only [digit,star_add,star_neg,hp]
  have hl : star (Lab d.1).1 = (Lab d.1).1 ∧ star (Lab d.1).2.1 = (Lab d.1).2.1 ∧
      star (dirA p d.1) = dirA p d.1 ∧ star (dirB p d.1) = dirB p d.1 ∧
      star (piD p d.1) = piD p d.1 := by
    cases d.1 <;> simp only [Lab,dirA,dirB,piD,center,star_neg,star_inv₀,star_mul',
      star_add,star_zero,star_one,star_ofNat,hp,and_self]
  obtain ⟨hx,hy,ha,hb,hi⟩ := hl
  have hu : star (u:ℂ) = (u:ℂ) := by simp
  have hv : star (v:ℂ) = (v:ℂ) := by simp
  cases i <;> simp only [contactPoint,liftV,contact,star_add,star_sub,star_mul',star_pow,
    star_one,hx,hy,ha,hb,hi,hd,hu,hv,hp]

theorem embed_atPoint (p : Tuple) (hp : ∀ i, star (p i) = p i)
    (d : ContactId) (z : Direction) :
    embed (atPoint p (labelEquiv d.1) (digitEquiv d.2) z) =
    contactPoint p d (z.val 0) (z.val 1) := by
  let A := contactPoint p d (z.val 0) (z.val 1)
  have h : atPoint p (labelEquiv d.1) (digitEquiv d.2) z = realInput A := by
    simp only [atPoint,Equiv.symm_apply_apply,Prod.mk.eta]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i; fin_cases i <;> rfl
  rw [h]
  exact embed_realInput _ (contactPoint_real p hp d _ _)

theorem atPoint_continuous (p : Tuple) (i : Fin 3) (j : Fin 4) :
    Continuous (atPoint p i j) := by
  have hc (k : Slot) : Continuous (fun z : Direction =>
      (contactPoint p (labelEquiv.symm i,digitEquiv.symm j) (z.val 0) (z.val 1) k).re) := by
    have hclk (j : Fin 2) : Continuous (fun z : Direction => (z.val j : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_subtypeVal)
    cases k <;> simp only [contactPoint,liftV] <;> apply Complex.continuous_re.comp
    all_goals repeat' first | exact hclk _ | exact continuous_const | apply Continuous.mul | apply Continuous.add | apply Continuous.sub
  exact continuous_const.prodMk (continuous_subtypeVal.prodMk
    (continuous_pi (fun k => hc (slotU k))))

def atTarget (p : Tuple) (i : Fin 3) : U →ₗ[ℝ] ℝ :=
  (obsC p (labelEquiv.symm i,.a) 0).re • LinearMap.proj 0 +
  (obsC p (labelEquiv.symm i,.a) 1).re • LinearMap.proj 1

theorem obsC_real (p : Tuple) (hp : ∀ i, star (p i) = p i) (d : ContactId) (j : Fin 11) :
    ((obsC p d j).re : ℂ) = obsC p d j := by
  apply Complex.conj_eq_iff_re.mp
  rw [←Complex.star_def]
  simp only [obsC,obsForm,pInv,qInv,c₁,c₂,lengthC,digit,apply_ite star,star_mul',star_sub,
    star_add,star_div₀,star_neg,star_one,star_zero,hp]

theorem atTarget_eq (p : Tuple) (hp : ∀ i, star (p i) = p i)
    (d : ContactId) (a : U) :
    (atTarget p (labelEquiv d.1) a : ℂ) = observation p d (liftD (vertical a)) := by
  simp only [atTarget,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,
    Complex.ofReal_add,Complex.ofReal_mul,obsC_real p hp,Equiv.symm_apply_apply]
  rfl

/-- The only rank hypothesis is on the projected derivative itself at
the prescribed real contacts. -/
def FullRank (p : Tuple) := ∀ i j z,
  Function.Surjective ((realPolar p (atPoint p i j z)).comp uAxis)

#print axioms atPoint_continuous
#print axioms embed_atPoint
#print axioms atTarget_eq
end C2.Transfer
