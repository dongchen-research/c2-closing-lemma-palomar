module

public import AnalyticRigidity

@[expose] public section
/-! Sections 10.1–10.4 assembled, with exactly the real clock directions
and the coefficients of the two observed variables in Section 9. -/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic Closing.Analytic.Polar

theorem real_input_rigidity (p : Tuple) (hp : AlgebraicIndependent ℚ p)
    (w : ContactId → ℂ) (hw : ∀ d, w d ≠ 0) (J : Test → Vec) (s : ℂ)
    (H : RealInputs p (actualFamily p (obsC p)) w J s) :
    ∃ z : Vec, (∀ c, z (clk c) = 0) ∧ ∀ r input,
      dot (asJ (J r)) input = project p r (allD p z input)/2 := by
  apply section10 p hp (obs p) (obs_ne p hp) w hw J s
  rw [show bigObs p (obs p) = obsC p from funext (fun d => funext (obs_map p d))]
  exact infinite_directions p _ w J s
    (Family.tangent_of_rank_data _ (actualRank p hp (obsC p))) (fun d => tan_ne d.1)
    (fun d i h₀ h₁ => by simp [actualFamily,obsC,obsForm,h₀,h₁])
    (fun _ _ _ _ _ => rfl) H

def vertD (p : Tuple) (d : ContactId) (u v : ℂ) (x : Lift ℂ) (r : Test) :=
  project p r (derivative (contact p d.1 d.2) (gRow p) (fRow p) (gBase p) (fBase p)
        (a₀ p) (a₁ p) (a₂ p) 1 u v x)/2

def valueJ (p : Tuple) (J : Test → Vec) (d : ContactId) (u v : ℂ) (r : Test) :=
  dot (asJ (J r)) (liftV (contact p d.1 d.2) 1 u v)

def observation (p : Tuple) (d : ContactId) (x : Lift ℂ) :=
  obsC p d 0 * x.x + obsC p d 1 * x.y

abbrev Rows := ContactId → ℂ → ℂ → (Test → ℂ) → ℂ
def DualRows (p : Tuple) (L : Rows) : Prop :=
  ∀ d (u v : ℝ), u^2 + v^2 = 1 →
    (Function.Surjective (vertD p d u v)) ∧
     ∀ x, L d u v (vertD p d u v x) = observation p d x
def response (p : Tuple) (w : ContactId → ℂ) (L : Rows) (J : Test → Vec) (u v : ℝ) :=
  ∑ d, w d * L d u v (valueJ p J d u v)

theorem constant_to_inputs (p : Tuple) (w : ContactId → ℂ) (L : Rows) (hL : DualRows p L)
    (J : Test → Vec) (s : ℂ)
    (hs : ∀ u v : ℝ, u^2+v^2=1 → response p w L J u v = s) :
    RealInputs p (actualFamily p (obsC p)) w J s := by
  intro t
  let u := (1-t^2)/(1+t^2)
  let v := (2*t)/(1+t^2)
  have he : u^2 + v^2 = 1 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one]
    exact real_circle t
  choose x hx using fun d => (hL d u v he).1 (valueJ p J d u v)
  refine ⟨x,?_,?_⟩
  · rw [← hs u v he]
    apply Finset.sum_congr rfl
    intro d _
    rw [←hx d,(hL d u v he).2]
    rfl
  · intro l e r
    have h := congrFun (hx (l,e)) r
    change 2 * valueJ p J (l,e) u v r = _
    rw [←h,vertD,mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
    rfl

theorem circle_rigidity (p : Tuple) (hp : AlgebraicIndependent ℚ p)
    (w : ContactId → ℂ) (hw : ∀ d, w d ≠ 0) (L : Rows) (hL : DualRows p L)
    (J : Test → Vec) (s : ℂ)
    (hs : ∀ u v : ℝ, u^2+v^2=1 → response p w L J u v = s) :
    ∃ z : Vec, (∀ c, z (clk c) = 0) ∧ ∀ r input,
      dot (asJ (J r)) input = project p r (allD p z input)/2 :=
  real_input_rigidity p hp w hw J s (constant_to_inputs p w L hL J s hs)

#print axioms circle_rigidity
end C2.Transfer
