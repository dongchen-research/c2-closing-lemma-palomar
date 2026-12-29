module

public import RealPolar

@[expose] public section
/-! Passing between real linear errors and the complex rows in the angular
test. The complex response is exactly the complexification of the real one. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Angular

def complexLinear (J : ErrorMap) (r : Test) : Vec →ₗ[ℂ] ℂ :=
  ∑ i : Slot, (LinearMap.proj i : Vec →ₗ[ℂ] ℂ).smulRight
    (J (readSlots (Pi.single i 1)) (testEquiv r) : ℂ)

def complexJ (J : ErrorMap) (r : Test) := dual (complexLinear J r)

theorem complexLinear_apply (J : ErrorMap) (r : Test) (a : Vec) :
    complexLinear J r a = ∑ i : Slot, a i * (J (readSlots (Pi.single i 1)) (testEquiv r) : ℂ) := by
  simp only [complexLinear,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    smul_eq_mul]

theorem complexJ_real (J : ErrorMap) (r : Test) (i : Slot) :
    star (complexJ J r i) = complexJ J r i := by
  unfold complexJ dual
  simp only [complexLinear_apply,star_sum,star_mul']
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k=i <;> simp [h]

theorem complexJ_embed (J : ErrorMap) (r : Test) (a : V) :
    dot (asJ (complexJ J r)) (embed a) = embedOut (J a) r := by
  have e : a = readSlots (∑ i : Slot, writeSlots a i • Pi.single i 1) := by
    rw [←read_write a]
    congr 1
    funext j
    simp [Finset.sum_apply,Pi.single_apply,read_write]
  rw [complexJ,dual_row,complexLinear_apply,embedOut]
  conv_rhs => rw [e]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_sum,Complex.ofReal_mul,embed]

def direction (u v : ℂ) : Direction :=
  if h : u.re^2 + v.re^2 = 1 then ⟨![u.re,v.re],h⟩ else ⟨![1,0], by norm_num⟩

theorem direction_of_real (u v : ℝ) (h : u^2+v^2=1) :
    direction u v = ⟨![u,v],h⟩ := by simp [direction,h]

def complexRows (D : System) : Rows := fun d u v y =>
  let L := D.L (labelEquiv d.1) (digitEquiv d.2) (direction u v)
  (L (realOut y) : ℂ) + Complex.I * L (imagOut y)

theorem complexRows_apply (D : System) (d : ContactId) (u v : ℝ) (h : u^2+v^2=1)
    (x y : Y) :
    complexRows D d u v (embedOut x + Complex.I • embedOut y) =
      (D.L (labelEquiv d.1) (digitEquiv d.2) ⟨![u,v],h⟩ x : ℂ) +
      Complex.I * D.L (labelEquiv d.1) (digitEquiv d.2) ⟨![u,v],h⟩ y := by
  have hx : realOut (embedOut x + Complex.I • embedOut y) = x := by
    funext i; simp [realOut,embedOut]
  have hy : imagOut (embedOut x + Complex.I • embedOut y) = y := by
    funext i; simp [imagOut,embedOut]
  simp only [complexRows,direction_of_real u v h,hx,hy]

theorem complexRows_embed (D : System) (d : ContactId) (u v : ℝ) (h : u^2+v^2=1) (x : Y) :
    complexRows D d u v (embedOut x) =
      (D.L (labelEquiv d.1) (digitEquiv d.2) ⟨![u,v],h⟩ x : ℂ) := by
  have hz : imagOut (embedOut x) = 0 := by funext i; simp [imagOut,embedOut]
  simp [complexRows,direction_of_real u v h,realOut_embed,hz]

def complexWeight (D : System) (e : Digit) : ℂ := D.w (digitEquiv e)

theorem complexWeight_sum (D : System) (hw : ∑ e, D.w e = 0) :
    ∑ i, complexWeight D i = 0 := by
  simp only [complexWeight,←Complex.ofReal_sum,Equiv.sum_comp digitEquiv,hw,Complex.ofReal_zero]

#print axioms complexJ_embed
end C2.Transfer
