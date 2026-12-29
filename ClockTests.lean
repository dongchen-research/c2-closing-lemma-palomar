module

public import Euler

@[expose] public section
/-! The part of the clock bound needed for the tests in Section 10.5. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic Closing.Analytic.Polar

/-- At horizontal clock zero, a real zero must be the origin.
This is the exact consequence used of the two bounds of Proposition 2.2(1). -/
def ClockExclusion (p : Tuple) : Prop :=
  ∀ a : Vec, (∀ i, star (a i) = a i) → a .u = 0 → a .v = 0 → quadG p a = 0 → a = 0

def axisH : Vec := Pi.single .h 1

theorem axisH_real (i : Slot) : star (axisH i) = axisH i := by
  cases i <;> simp [axisH]

def constJ (μ : Test → ℂ) (r : Test) : Vec := Pi.single .h (μ r)

theorem constJ_value (μ : Test → ℂ) (a : Vec) (r : Test) :
    dot (asJ (constJ μ r)) a = μ r * a .h := by
  simp [constJ,asJ,dot]

theorem constJ_real (μ : Test → ℂ) (h : ∀ r, star (μ r) = μ r) (r : Test) (i : Slot) :
    star (constJ μ r i) = constJ μ r i := by
  cases i <;> simp [constJ,h]

theorem constant_translation (p : Tuple) (hc : ClockExclusion p) (μ : Test → ℂ)
    (z : Vec) (hz : ∀ c, z (clk c) = 0) (hr : ∀ i, star (z i) = z i)
    (ht : ∀ r a, dot (asJ (constJ μ r)) a = project p r (allD p z a)/2) : μ = 0 := by
  have eq (r : Test) (a : Vec) : μ r * a .h = diffG p a z r := by
    rw [←constJ_value,ht,diffG_vert p a z hz]
  have hzero : z = 0 := by
    apply hc z hr (hz .u) (hz .v)
    funext r
    have h := eq r z
    rw [diffG_double, show z .h = 0 from hz .h,mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
  funext r
  have h := eq r axisH
  simpa [hzero,axisH,diffG,quadG_zero] using h

set_option maxHeartbeats 4000000 in
theorem inputQuadrics_star (p : Tuple) (hp : ∀ i, star (p i) = p i) (a : Vec) (i : Form) :
    star (entry (inputQuadrics p a) i) = entry (inputQuadrics p (star a)) i := by
  cases i <;> dsimp only [inputQuadrics,entry,forms,output,liftD,aux,Wa,V,Closing.Analytic.Polar.Xi,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formK,formW,baseL,baseK,baseW,Row.A,Row.F,Row.m,
    gRow,fRow,yrow,gBase,fBase,contact,baseRow,a₀,a₁,a₂,center,digit,piD]
  all_goals simp only [star_add,star_sub,star_mul',star_neg,star_div₀,star_inv₀,star_pow,star_ofNat,
    star_one,star_zero,Pi.star_apply,hp]

theorem quadG_star (p : Tuple) (hp : ∀ i, star (p i) = p i) (a : Vec) (r : Test) :
    star (quadG p a r) = quadG p (star a) r := by
  simp only [quadG,project,star_sum,star_mul',hp,inputQuadrics_star p hp]

def hLinear (p : Tuple) (r : Test) : Vec →ₗ[ℂ] ℂ where
  toFun a := diffG p axisH a r
  map_add' a b := congrFun (diffG_add p axisH a b) r
  map_smul' t a := diffG_scale p axisH a t r

def hJ (p : Tuple) (r : Test) := dual (hLinear p r)

theorem hJ_value (p : Tuple) (a : Vec) (r : Test) :
    dot (asJ (hJ p r)) a = diffG p a axisH r := by
  rw [hJ,dual_row,diffG_comm]
  rfl

theorem hJ_real (p : Tuple) (hp : ∀ i, star (p i) = p i) (r : Test) (i : Slot) :
    star (hJ p r i) = hJ p r i := by
  have he : star axisH = axisH := funext axisH_real
  have ha : star (Pi.single i 1 : Vec) = Pi.single i 1 := by
    funext j; by_cases hi : j = i <;> simp [hi]
  change star (diffG p axisH (Pi.single i 1) r) = diffG p axisH (Pi.single i 1) r
  have hs : star (axisH + (Pi.single i 1 : Vec)) = axisH + Pi.single i 1 := by
    funext j
    have h1 := congrFun he j
    have h2 := congrFun ha j
    simp only [Pi.star_apply,Pi.add_apply,star_add] at h1 h2 ⊢
    rw [h1,h2]
  simp only [diffG,Pi.sub_apply,star_sub,quadG_star p hp,hs,he,ha]

theorem h_translation_impossible (p : Tuple) (hc : ClockExclusion p)
    (z : Vec) (hz : ∀ c, z (clk c) = 0) (hr : ∀ i, star (z i) = z i)
    (ht : ∀ r a, dot (asJ (hJ p r)) a = project p r (allD p z a)/2) : False := by
  let a := axisH - z
  have he (r : Test) : diffG p a axisH r = diffG p a z r := by
    rw [←hJ_value,ht,diffG_vert p a z hz]
  have hzero : a = 0 := by
    apply hc a
    · intro i; simp only [a,Pi.sub_apply,star_sub,hr,axisH_real]
    · simp [a,axisH,show z .u = 0 from hz .u]
    · simp [a,axisH,show z .v = 0 from hz .v]
    funext r
    have h := congrFun (diffG_add p a a z) r
    rw [show a + z = axisH from sub_add_cancel axisH z,Pi.add_apply,diffG_double,he] at h
    apply (mul_eq_zero.mp (show 2 * quadG p a r = 0 from ?_)).resolve_left (by norm_num)
    linear_combination -h
  have h := congrFun hzero .h
  simp [a,axisH,show z .h = 0 from hz .h] at h

#print axioms constant_translation
#print axioms h_translation_impossible
#print axioms hJ_real
end C2.Transfer
