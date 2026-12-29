module

public import ClosingVerification.CarryRound

@[expose] public section
/-! Taylor remainders before and after shifting the argument. -/
namespace Closing.CarryImprovement
variable [des : Design]
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open DigitsReal
noncomputable section

private theorem fourth_diff {x y m : ℝ} (hx : |x| ≤ 2*m) (hy : |y| ≤ m) :
    |x^4-y^4| ≤ |x-y| * (15*m^3) := by
  have hm : 0 ≤ m := (abs_nonneg _).trans hy
  have h₁ : |x+y| ≤ 3*m := by linarith [abs_add_le x y]
  have h₂ : |x^2+y^2| ≤ 5*m^2 := by
    rw [abs_of_nonneg (by positivity)]
    have hxx := pow_le_pow_left₀ (abs_nonneg x) hx 2
    have hyy := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at hxx hyy
    linarith
  have h₃ : |(x+y)*(x^2+y^2)| ≤ 15*m^3 := by
    rw [abs_mul]
    linarith [mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)]
  rw [show x^4-y^4 = (x-y)*((x+y)*(x^2+y^2)) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)

theorem fourth_shift {x y t K : ℝ} (hk : 1 ≤ K) (ht : 0 < t) (ht' : t ≤ 1)
    (h : |x-y| ≤ K*t^2) :
    |x|^5 + |x^4-y^4| ≤ 64*K^5 * (t^4+|y|^5+t^2*|y|^3) := by
  have hk' : 0 < K := by linarith
  have ha : |x| ≤ |y| + K*t^2 := by linarith [abs_add_le (x-y) y, show |x-y+y| = |x| by ring_nf]
  rcases le_total (K*t^2) |y| with h' | h'
  · have hx : |x| ≤ 2*|y| := by linarith
    have hm := (fourth_diff hx le_rfl).trans
      (mul_le_mul_of_nonneg_right h (by positivity))
    have hn := pow_le_pow_left₀ (abs_nonneg x) hx 5
    have hk5 : K ≤ K^5 := by simpa using
      (pow_le_pow_right₀ hk (by decide : 1 ≤ (5:ℕ)))
    have hk5' : 1 ≤ K^5 := one_le_pow₀ hk
    linarith [mul_le_mul_of_nonneg_right hk5 (show 0 ≤ t^2*|y|^3 by positivity),
      mul_le_mul_of_nonneg_right hk5' (show 0 ≤ |y|^5 by positivity),
      show 0 ≤ K^5*t^4 by positivity,show 0 ≤ t^2*|y|^3 by positivity,
      show 0 ≤ |y|^5 by positivity,show 0 ≤ K*t^2*|y|^3 by positivity]
  · have hx : |x| ≤ 2*(K*t^2) := by linarith
    have hm := (fourth_diff hx h').trans
      (mul_le_mul_of_nonneg_right h (by positivity))
    have hn := pow_le_pow_left₀ (abs_nonneg x) hx 5
    have hk5 : K^4 ≤ K^5 := pow_le_pow_right₀ hk (by decide)
    have ht10 : t^10 ≤ t^4 := pow_le_pow_of_le_one ht.le ht' (by decide)
    have ht8 : t^8 ≤ t^4 := pow_le_pow_of_le_one ht.le ht' (by decide)
    linarith [mul_le_mul_of_nonneg_left ht10 (show 0 ≤ K^5 by positivity),
      mul_le_mul hk5 ht8 (by positivity) (by positivity),
      show 0 ≤ K^5*t^4 by positivity, show 0 ≤ K^5*|y|^5 by positivity,
      show 0 ≤ K^5*t^2*|y|^3 by positivity]

theorem shifted_taylor {x y t K B z a : ℝ}
    (hk : 1 ≤ K) (ht : 0 < t) (ht' : t ≤ 1) (h : |x-y| ≤ K*t^2)
    (ha : |a| ≤ B) (hz : |z-a*x^4| ≤ B*|x|^5) :
    |z-a*y^4| ≤ (64*B*K^5) * (t^4+|y|^5+t^2*|y|^3) := by
  have hb : 0 ≤ B := (abs_nonneg _).trans ha
  have hp := mul_le_mul_of_nonneg_left (fourth_shift hk ht ht' h) hb
  have hm := mul_le_mul_of_nonneg_right ha (abs_nonneg (x^4-y^4))
  rw [← abs_mul] at hm
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hm,abs_le.mp hz]

/-- At the central input of the new link, the argument is perturbed
by O(θ³). Division by r = θ⁴ then costs only O(θ² + θ M⁵). -/
theorem central_taylor {x T t K B z a M : ℝ}
    (hk : 1 ≤ K) (ht : 0 < t) (ht' : t ≤ 1) (h : |x-t*T| ≤ K*t^3)
    (ha : |a| ≤ B) (hz : |z-a*x^4| ≤ B*|x|^5)
    (hT : |T| ≤ M) (hm : M ≤ K) :
    |z - t^4*(a*T^4)| ≤ (64*B*K^5) * t^4 * (t^2+t*M^5) := by
  have hb : 0 ≤ B := (abs_nonneg _).trans ha
  have hk' : 0 < K := by linarith
  have hm' : 0 ≤ M := (abs_nonneg _).trans hT
  have hy : |t*T| ≤ t*K := by rw [abs_mul,abs_of_pos ht]; gcongr; exact hT.trans hm
  have ht3 : t^3 ≤ t := by simpa using
    (pow_le_pow_of_le_one ht.le ht' (by decide : 1 ≤ (3:ℕ)))
  have hxt : |x| ≤ |t*T| + K*t^3 := by
    have h' := abs_add_le (x-t*T) (t*T)
    rw [sub_add_cancel] at h'
    linarith
  have hx : |x| ≤ 2*(t*K) := by linarith [mul_le_mul_of_nonneg_left ht3 hk'.le]
  have dx := (fourth_diff hx hy).trans (mul_le_mul_of_nonneg_right h (by positivity))
  have df := mul_le_mul ha dx (abs_nonneg _) hb
  rw [← abs_mul] at df
  have h5 : |x|^5 ≤ 32*K^5*t^6 + 32*t^5*M^5 := by
    rcases le_total |t*T| (K*t^3) with h' | h'
    · have hxx : |x| ≤ 2*(K*t^3) := by linarith
      have tt : t^15 ≤ t^6 := pow_le_pow_of_le_one ht.le ht' (by decide)
      linarith [pow_le_pow_left₀ (abs_nonneg _) hxx 5,
        mul_le_mul_of_nonneg_left tt (show 0 ≤ K^5 by positivity),
        show 0 ≤ t^5*M^5 by positivity]
    · have hxx : |x| ≤ 2*(t*M) := by
        have h₀ : |t*T| ≤ t*M := by rw [abs_mul,abs_of_pos ht]; gcongr
        linarith
      linarith [pow_le_pow_left₀ (abs_nonneg _) hxx 5,show 0 ≤ K^5*t^6 by positivity]
  have hk5 : K^4 ≤ K^5 := pow_le_pow_right₀ hk (by decide)
  have hk5' : 1 ≤ K^5 := one_le_pow₀ hk
  rw [abs_le]
  constructor <;> linarith [abs_le.mp df, abs_le.mp hz,
    mul_le_mul_of_nonneg_left h5 hb,
    mul_le_mul_of_nonneg_left hk5 (show 0 ≤ B*t^6 by positivity),
    mul_le_mul_of_nonneg_left hk5' (show 0 ≤ B*t^5*M^5 by positivity),
    show 0 ≤ B*K^5*t^6 by positivity, show 0 ≤ B*t^5*M^5 by positivity]

#print axioms shifted_taylor
#print axioms central_taylor
end
end Closing.CarryImprovement

