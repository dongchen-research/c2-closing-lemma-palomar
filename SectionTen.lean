module

public import CircleRigidity
public import RealDescent

@[expose] public section
/-! Section 10. A real pencil with algebraically independent coefficients.
The dual rows and unit-direction surjectivity are the hypotheses proved
in Section 9 of the manuscript. No selected sample directions are used. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic Closing.Analytic.Polar

def Translates (p : Tuple) (J : Test → Vec) :=
  ∃ z : Vec, (∀ c, z (clk c) = 0) ∧ (∀ i, star (z i) = z i) ∧ ∀ r input,
      dot (asJ (J r)) input = project p r (allD p z input)/2

theorem translation_zero (p : Tuple) (w : Digit → ℂ) (hw : ∑ i, w i = 0)
    (L : Rows) (hL : DualRows p L) (J : Test → Vec) (h : Translates p J)
    (u v : ℝ) (he : u^2+v^2 = 1) :
    response p (fun i => w i.2) L J u v = 0 := by
  obtain ⟨z,_,_,e⟩ := h
  have hz (d : ContactId) : valueJ p J d u v = vertD p d u v (liftD z) := by
    funext r
    unfold valueJ
    rw [e,at_contact]
    rfl
  have key (l : Label) (j : Digit) :
      L (l,j) u v (valueJ p J (l,j) u v) = observation p (l,.a) (liftD z) := by
    rw [hz,(hL (l,j) u v he).2]
    rfl
  unfold response
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro l _
  simp only [key,← Finset.sum_mul,hw,zero_mul]

theorem section_ten (p : Tuple) (hp : AlgebraicIndependent ℚ p)
    (hreal : ∀ i, star (p i) = p i) (w : Digit → ℂ) (hn : ∀ i, w i ≠ 0)
    (hw : ∑ i, w i = 0) (L : Rows) (hL : DualRows p L)
    (J : Test → Vec) (hJ : ∀ r i, star (J r i) = J r i) (s : ℂ) :
    (∀ u v : ℝ, u^2+v^2=1 → response p (fun i => w i.2) L J u v = s) ↔
      Translates p J ∧ s = 0 := by
  constructor
  · intro H
    have h := descend_translation p J hreal hJ (circle_rigidity p hp (fun i => w i.2)
      (fun d => hn d.2) L hL J s H)
    exact ⟨h,(H 1 0 (by norm_num)).symm.trans (translation_zero p w hw L hL J h 1 0 (by norm_num))⟩
  · rintro ⟨h,rfl⟩
    exact translation_zero p w hw L hL J h

#print axioms section_ten
end C2.Transfer
