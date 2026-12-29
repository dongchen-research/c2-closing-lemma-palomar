module

public import Bridge

@[expose] public section
/-! Descend the complex translating vector to a real translating vector. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic Closing.Analytic.Polar

set_option maxHeartbeats 12000000 in
theorem allD_direction (p : Tuple) (a z w : Vec) (t : ℂ) :
    allD p (z+t • w) a = allD p z a + t • allD p w a := by
  unfold allD
  generalize contact p .o .a = c
  generalize gRow p = g
  generalize fRow p = f
  generalize gBase p = v₁
  generalize fBase p = v₂
  generalize a₀ p = r
  generalize a₁ p = s
  generalize a₂ p = y
  dsimp only [forms,output,liftD,mix,aux,Wa,V,Closing.Analytic.Polar.Xi,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formK,formW,baseL,baseK,baseW,Row.A,Row.F]
  simp only [Pi.add_apply,Pi.smul_apply,Prod.mk_add_mk,Prod.mk_sub_mk,Prod.smul_mk,Prod.mk.injEq,
    smul_eq_mul,div_eq_mul_inv,one_mul,neg_one_mul]
  repeat' apply And.intro
  all_goals ring

set_option maxHeartbeats 4000000 in
theorem allD_star (p : Tuple) (hp : ∀ i, star (p i) = p i) (a z : Vec) (i : Form) :
    star (entry (allD p z a) i) = entry (allD p (star z) (star a)) i := by
  cases i <;> dsimp only [allD,entry,forms,output,liftD,mix,aux,Wa,V,Closing.Analytic.Polar.Xi,
    fullL₁,fullL₂,fullK₁,fullK₂,formL,formK,formW,baseL,baseK,baseW,Row.A,Row.F,Row.m,
    gRow,fRow,yrow,gBase,fBase,contact,baseRow,a₀,a₁,a₂,center,digit,piD,Prod.mk_sub_mk]
  all_goals simp only [star_add,star_sub,star_mul',star_neg,star_div₀,star_inv₀,star_pow,star_ofNat,
    star_one,star_zero,Pi.star_apply,hp]

theorem trans_star (p : Tuple) (hp : ∀ i, star (p i) = p i) (r : Test) (a z : Vec) :
    star (transRow p r z a) = transRow p r (star z) (star a) := by
  simp only [transRow,project,star_sum,star_div₀,star_ofNat,star_mul',hp,allD_star p hp]

theorem trans_direction (p : Tuple) (r : Test) (a z w : Vec) (t : ℂ) :
    transRow p r (z+t • w) a = transRow p r z a + t * transRow p r w a := by
  simp only [transRow,allD_direction,project_mix]
  ring

theorem descend_translation (p : Tuple) (J : Test → Vec) (hp : ∀ i, star (p i) = p i)
    (hJ : ∀ r i, star (J r i) = J r i)
    (h : ∃ z : Vec, (∀ c, z (clk c) = 0) ∧ ∀ r input,
      dot (asJ (J r)) input = project p r (allD p z input)/2) :
    ∃ z : Vec, (∀ c, z (clk c) = 0) ∧ (∀ i, star (z i) = z i) ∧ ∀ r input,
      dot (asJ (J r)) input = project p r (allD p z input)/2 := by
  obtain ⟨z,hc,he⟩ := h
  refine ⟨(2:ℂ)⁻¹ • (z + star z), ?_, ?_, ?_⟩
  · intro c; simp [hc]
  · intro i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.star_apply,star_mul',star_inv₀,
      star_ofNat,star_add,star_star,add_comm (star (z i)) (z i)]
  intro r a
  have hstar := congrArg star (he r (star a))
  change star (dot (asJ (J r)) (star a)) = star (transRow p r z (star a)) at hstar
  have hss : star (star a) = a := by funext j; simp only [Pi.star_apply, star_star]
  rw [trans_star p hp,hss] at hstar
  have hreal : star (dot (asJ (J r)) (star a)) = dot (asJ (J r)) a := by
    simp only [dot,asJ,star_add,star_mul',Pi.star_apply,hJ,star_star]
  rw [hreal] at hstar
  have h₀ : transRow p r 0 a = 0 := by
    have hzero := trans_direction p r a 0 0 1
    simp only [smul_zero,zero_add,one_mul] at hzero
    exact left_eq_add.mp hzero
  have hadd : transRow p r (z + star z) a = transRow p r z a + transRow p r (star z) a := by
    simpa using trans_direction p r a z (star z) 1
  have eq := trans_direction p r a 0 (z+star z) (2:ℂ)⁻¹
  rw [zero_add,h₀,zero_add,hadd,←hstar] at eq
  change _ = transRow p r _ a
  rw [eq, he r a]
  unfold transRow
  ring
#print axioms descend_translation
end C2.Transfer
