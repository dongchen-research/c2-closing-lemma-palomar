module

public import ClockTests
public import SectionTen

@[expose] public section
/-! On the unit circle the constant test separates constant vectors, and
the radial test cannot vanish identically. No linearity assumption on L is
required, since it follows from the two defining conditions for the rows. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic Closing.Analytic.Polar

def contactPoint (p : Tuple) (d : ContactId) (u v : ℝ) : Vec :=
  liftV (contact p d.1 d.2) 1 u v

theorem contact_vertical (p : Tuple) (d : ContactId) (u v : ℝ) (z : Vec)
    (hz : ∀ c, z (clk c) = 0) :
    diffG p (contactPoint p d u v) z = vertD p d u v (liftD z) := by
  funext r
  rw [diffG_vert _ _ _ hz,contactPoint,at_contact]
  rfl

theorem contact_lift (p : Tuple) (d : ContactId) (u v : ℝ) (z : Lift ℂ) :
    diffG p (contactPoint p d u v) (fromLift z) = vertD p d u v z :=
  contact_vertical p d u v (fromLift z) (by intro c; cases c <;> rfl)

theorem row_observe (p : Tuple) (L : Rows) (hL : DualRows p L)
    (d : ContactId) (u v : ℝ) (hu : u^2+v^2=1) (z : Vec) (hz : ∀ c, z (clk c) = 0) :
    L d u v (diffG p (contactPoint p d u v) z) = observation p d (liftD z) := by
  rw [contact_vertical _ _ _ _ _ hz,(hL d u v hu).2]

theorem row_add (p : Tuple) (L : Rows) (hL : DualRows p L)
    (d : ContactId) (u v : ℝ) (hu : u^2+v^2=1) (x y : Test → ℂ) :
    L d u v (x+y) = L d u v x + L d u v y := by
  obtain ⟨a,rfl⟩ := (hL d u v hu).1 x
  obtain ⟨b,rfl⟩ := (hL d u v hu).1 y
  rw [(hL d u v hu).2 a,(hL d u v hu).2 b,←contact_lift,←contact_lift,←diffG_add]
  rw [row_observe p L hL d u v hu _ (by intro c; cases c <;> simp [clk,fromLift])]
  simp only [observation,liftD,Pi.add_apply,fromLift]
  ring

theorem row_zero (p : Tuple) (L : Rows) (hL : DualRows p L)
    (d : ContactId) (u v : ℝ) (hu : u^2+v^2=1) : L d u v 0 = 0 := by
  have hz := row_add p L hL d u v hu 0 0
  rw [add_zero] at hz
  exact left_eq_add.mp hz

theorem row_sub (p : Tuple) (L : Rows) (hL : DualRows p L)
    (d : ContactId) (u v : ℝ) (hu : u^2+v^2=1) (x y : Test → ℂ) :
    L d u v (x-y) = L d u v x - L d u v y := by
  rw [eq_sub_iff_add_eq,←row_add p L hL d u v hu,sub_add_cancel]

def constantResponse (w : Digit → ℂ) (L : Rows) (μ : Test → ℂ) (u v : ℝ) :=
  ∑ d : ContactId, w d.2 * L d u v μ

theorem valueJ_constant (p : Tuple) (d : ContactId) (u v : ℂ) (μ : Test → ℂ) :
    valueJ p (constJ μ) d u v = μ := by
  funext r
  rw [valueJ,constJ_value]
  exact mul_one _

theorem constant_test_injective (p : Tuple) (hp : AlgebraicIndependent ℚ p)
    (hr : ∀ i, star (p i) = p i) (hc : ClockExclusion p)
    (w : Digit → ℂ) (hn : ∀ i, w i ≠ 0) (hw : ∑ i, w i = 0) (L : Rows) (hL : DualRows p L)
    (μ ν : Test → ℂ) (hμ : ∀ r, star (μ r) = μ r) (hν : ∀ r, star (ν r) = ν r)
    (he : ∀ u v : ℝ, u^2+v^2=1 → constantResponse w L μ u v = constantResponse w L ν u v) :
    μ = ν := by
  have h (u v : ℝ) (hu : u^2+v^2=1) : response p (fun i => w i.2) L (constJ (μ-ν)) u v = 0 := by
    simp only [response,valueJ_constant,row_sub p L hL _ u v hu,mul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (he u v hu)
  obtain ⟨⟨z,hz,hzr,hzt⟩,_⟩ := (section_ten p hp hr w hn hw L hL (constJ (μ-ν))
    (constJ_real _ (by intro r; simp [hμ,hν,star_sub])) 0).mp h
  exact sub_eq_zero.mp (constant_translation p hc _ z hz hzr hzt)

/-- The radial velocity in the two clock variables, with h and U fixed. -/
def radialVelocity (u v : ℝ) : Vec
  | .u => u
  | .v => v
  | _ => 0

def radialResponse (p : Tuple) (w : Digit → ℂ) (L : Rows) (u v : ℝ) :=
  ∑ d : ContactId, w d.2 * L d u v (diffG p (contactPoint p d u v) (radialVelocity u v))

def ContactZeros (p : Tuple) : Prop :=
  ∀ d (u v : ℝ), u^2+v^2=1 → quadG p (contactPoint p d u v) = 0

theorem contact_split (p : Tuple) (d : ContactId) (u v : ℝ) :
    axisH + radialVelocity u v + fromLift (liftD (contactPoint p d u v)) = contactPoint p d u v := by
  funext i
  cases i <;> simp [axisH,radialVelocity,fromLift,liftD,contactPoint,liftV]

theorem radial_identity (p : Tuple) (hz : ContactZeros p) (L : Rows) (hL : DualRows p L)
    (d : ContactId) (u v : ℝ) (hu : u^2+v^2=1) :
    L d u v (valueJ p (hJ p) d u v) +
      L d u v (diffG p (contactPoint p d u v) (radialVelocity u v)) +
      observation p (d.1,.a) (liftD (contactPoint p (d.1,.a) u v)) = 0 := by
  have e : diffG p (contactPoint p d u v)
      (axisH + radialVelocity u v + fromLift (liftD (contactPoint p d u v))) = 0 := by
    rw [contact_split]
    funext r; rw [diffG_double,hz d u v hu,Pi.zero_apply,mul_zero]
  have h := congrArg (L d u v) e
  rw [diffG_add,diffG_add,row_add p L hL d u v hu,row_add p L hL d u v hu,
    contact_lift,(hL d u v hu).2,row_zero p L hL d u v hu] at h
  have eJ : valueJ p (hJ p) d u v = diffG p (contactPoint p d u v) axisH :=
    funext (fun r => hJ_value p _ r)
  rw [eJ]
  exact h

theorem radial_sum (p : Tuple) (hz : ContactZeros p)
    (w : Digit → ℂ) (hw : ∑ i, w i = 0) (L : Rows) (hL : DualRows p L)
    (u v : ℝ) (hu : u^2+v^2=1) :
    response p (fun i => w i.2) L (hJ p) u v + radialResponse p w L u v = 0 := by
  unfold response radialResponse
  rw [←Finset.sum_add_distrib,Fintype.sum_prod_type]
  apply Finset.sum_eq_zero; intro l _
  have e (i : Digit) :
      L (l,i) u v (valueJ p (hJ p) (l,i) u v) +
      L (l,i) u v (diffG p (contactPoint p (l,i) u v) (radialVelocity u v)) =
      -observation p (l,.a) (liftD (contactPoint p (l,.a) u v)) :=
    eq_neg_of_add_eq_zero_left (radial_identity p hz L hL (l,i) u v hu)
  simp only [←mul_add,e,←Finset.sum_mul,hw,zero_mul]

theorem radial_test_nonzero (p : Tuple) (hp : AlgebraicIndependent ℚ p)
    (hr : ∀ i, star (p i) = p i) (hc : ClockExclusion p) (hz : ContactZeros p)
    (w : Digit → ℂ) (hn : ∀ i, w i ≠ 0) (hw : ∑ i, w i = 0)
    (L : Rows) (hL : DualRows p L) :
    ∃ u v : ℝ, u^2+v^2=1 ∧ radialResponse p w L u v ≠ 0 := by
  by_contra! h
  have he (u v : ℝ) (hu : u^2+v^2=1) : response p (fun i => w i.2) L (hJ p) u v = 0 := by
    have eq := radial_sum p hz w hw L hL u v hu
    rw [h u v hu,add_zero] at eq
    exact eq
  obtain ⟨⟨z,hz,hzr,hzt⟩,_⟩ := (section_ten p hp hr w hn hw L hL _ (hJ_real p hr) 0).mp he
  exact h_translation_impossible p hc z hz hzr hzt

#print axioms constant_test_injective
#print axioms radial_test_nonzero
end C2.Transfer
