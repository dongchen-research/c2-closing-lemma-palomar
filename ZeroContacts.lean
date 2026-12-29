module

public import ContactRows

@[expose] public section
/-! At each of the twelve specified contacts the full list of quadrics
vanishes identically on the clock circle. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic Closing.Analytic.Polar
open ContactShape

theorem quartic_identity (p : Tuple) (c : ℂ) :
    c^4 - a₂ p*c^2 - a₁ p*c - a₀ p =
    (c-digit p .a)*(c-digit p .b)*(c-digit p .c)*(c-digit p .d) := by
  unfold a₀ a₁ a₂
  simp only [digit]
  ring

theorem quartic_value (p : Tuple) (e : Digit) :
    (digit p e ^ 2)^2 = a₀ p + a₁ p*digit p e + a₂ p*digit p e^2 := by
  have h := quartic_identity p (digit p e)
  have he : (digit p e - digit p .a)*(digit p e - digit p .b)*
      (digit p e - digit p .c)*(digit p e - digit p .d) = 0 := by cases e <;> simp
  rw [he] at h
  linear_combination h

theorem coeff_zero (p : Tuple) (e : Digit) :
    a₀ p = (digit p e ^ 2)^2 - a₁ p*digit p e - a₂ p*digit p e^2 := by
  linear_combination -quartic_value p e

set_option maxHeartbeats 2500000 in
theorem shapeAt_zero (p : Tuple) (hp : AlgebraicIndependent ℚ p) (l : Label) (e : Digit) :
    G₁ (contact p l e) (gRow p) (gBase p) = 0 ∧
    G₂ (contact p l e) (fRow p) (fBase p) = 0 := by
  have hg := tuple_one_add_g p hp
  have hla := tuple_one_add_lam p hp
  cases l <;> constructor
  all_goals
    simp only [G₁,G₂,B,contact,dirA,dirB,Lab,Row.F,Row.A,
      gRow,fRow,gBase,fBase,yrow,baseRow,center,piD,coeff_zero p e]
    field_simp
    ring

theorem inputs_zero (p : Tuple) (hp : AlgebraicIndependent ℚ p)
    (d : ContactId) (u v : ℝ) (hu : u^2+v^2=1) (i : Form) :
    entry (inputQuadrics p (contactPoint p d u v)) i = 0 := by
  obtain ⟨l,e⟩ := d
  have hc : (u:ℂ)^2+(v:ℂ)^2=1 := by exact_mod_cast hu
  have h := shapeAt_zero p hp l e
  have hz := all_rows (contact p l e) (gRow p) (fRow p) (gBase p) (fBase p)
      (a₀ p) (a₁ p) (a₂ p) u v (hp.transcendental .del).ne_zero
      (by cases l <;> simp [contact,Lab])
      (by cases l <;> simp [contact,Lab])
      (by cases l <;> simp [contact,Lab]) rfl (quartic_value p e) hc h.1 h.2 i
  have he : forms (contact p .o .a) (gRow p) (fRow p) (gBase p) (fBase p)
      (a₀ p) (a₁ p) (a₂ p) 1 u v (Z (contact p l e) u v) =
    forms (contact p l e) (gRow p) (fRow p) (gBase p) (fBase p)
      (a₀ p) (a₁ p) (a₂ p) 1 u v (Z (contact p l e) u v) :=
    global_rows _ _ _ _ _ rfl rfl _ _ _ _ _ _ _
  rw [←he] at hz
  exact hz

theorem contact_zeros (p : Tuple) (hp : AlgebraicIndependent ℚ p) : ContactZeros p := by
  intro d u v hu
  funext r
  simp only [quadG,project,inputs_zero p hp d u v hu,mul_zero,Finset.sum_const_zero,Pi.zero_apply]

theorem radial_test (p : Tuple) (hp : AlgebraicIndependent ℚ p)
    (hr : ∀ i, star (p i) = p i) (hc : ClockExclusion p)
    (w : Digit → ℂ) (hn : ∀ i, w i ≠ 0) (hw : ∑ i, w i = 0)
    (L : Rows) (hL : DualRows p L) :
    ∃ u v : ℝ, u^2+v^2=1 ∧ radialResponse p w L u v ≠ 0 :=
  radial_test_nonzero p hp hr hc (contact_zeros p hp) w hn hw L hL

#print axioms contact_zeros
#print axioms radial_test
end C2.Transfer
