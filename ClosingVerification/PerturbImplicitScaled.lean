module

public import ClosingVerification.PerturbImplicitOutput

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! An explicit inverse radius at scalar quotient r = s⁴. The closed
ball includes the O(s⁵) identification error at a common scalar input.
All smallness conditions are independent of the passage length. -/
noncomputable section
namespace Closing.PerturbImplicit
open Filter Topology Metric LinkRound
set_option maxHeartbeats 1200000
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P Q : F → F} {c b : F} {s r N M ε : ℝ}

def radius (N M : ℝ) : ℝ := 1/(8*N*M)
def allowance (N M : ℝ) : ℝ := radius N M / (16*N)

theorem radius_pos (hn : 1 ≤ N) (hm : 1 ≤ M) : 0 < radius N M := by
  have : 0 < N := by linarith
  have : 0 < M := by linarith
  unfold radius
  positivity

theorem allowance_pos (hn : 1 ≤ N) (hm : 1 ≤ M) : 0 < allowance N M := by
  have : 0 < N := by linarith
  exact div_pos (radius_pos hn hm) (by positivity)

theorem radius_mul (hs : 0 < s) (hn : 1 ≤ N) (hm : 1 ≤ M) :
    radius (N/s^4) M = radius N M*s^4 := by
  have : 0 < N := by linarith
  have : 0 < M := by linarith
  unfold radius
  field_simp

theorem allowance_mul (hs : 0 < s) (hn : 1 ≤ N) (hm : 1 ≤ M) :
    allowance (N/s^4) M = allowance N M*s^8 := by
  have : 0 < N := by linarith
  unfold allowance
  rw [radius_mul hs hn hm]
  field_simp

theorem margin (hn : 1 ≤ N) (hm : 1 ≤ M) (_he : 0 ≤ ε)
    (h : ε ≤ allowance N M) :
    2*N*(ε+M*radius N M) ≤ 1 ∧ 8*N*ε < radius N M := by
  have hN : 0 < N := by linarith
  have hM : 0 < M := by linarith
  unfold allowance at h
  have hr := radius_pos hn hm
  have hb := (le_div_iff₀ (by positivity : 0 < 16*N)).mp h
  have ha : 8*N*M*radius N M = 1 := by unfold radius; field_simp
  have hc : 1 ≤ N*M := one_le_mul_of_one_le_of_one_le hn hm
  constructor <;> linarith only [ha,hb,hr,mul_le_mul_of_nonneg_right hc hr.le]

structure Defect (P Q : F → F) (c b : F) (r M ε : ℝ) : Prop where
  base : Q c = b
  smooth : ∀ w ∈ closedBall c r, ContDiffAt ℝ 2 P w
  reference : ∀ w ∈ closedBall c r, ContDiffAt ℝ 2 Q w
  constant : ∀ w ∈ closedBall c r, second Q w = second Q c
  size : ‖second Q c‖ ≤ M
  value : ‖P c - Q c‖ ≤ ε
  first : ∀ w ∈ closedBall c r, ‖fderiv ℝ P w - fderiv ℝ Q w‖ ≤ ε
  second_error : ∀ w ∈ closedBall c r, ‖second P w - second Q w‖ ≤ ε

theorem Defect.scaled (h : Defect P Q c b (radius N M*s^4) M ε)
    (hs : 0 < s) (hs' : s ≤ 1) (hn : 1 ≤ N) (hm : 1 ≤ M)
    (he : ε ≤ allowance N M*s^8) (hi : ∀ v, ‖v‖ ≤ N/s^4 * ‖fderiv ℝ Q c v‖) :
    Tube P Q c b (radius N M*s^4) (N/s^4) M ε := by
  have hN : 1 ≤ N/s^4 :=
    (one_le_div (by positivity : 0 < s^4)).mpr ((pow_le_one₀ hs.le hs').trans hn)
  have hε : 0 ≤ ε := (norm_nonneg _).trans h.value
  rw [← allowance_mul hs hn hm] at he
  have ht := margin hN hm hε he
  rw [radius_mul hs hn hm] at ht
  exact ⟨mul_pos (radius_pos hn hm) (by positivity),hN,hm,hε,ht.1,ht.2,
    h.base,hi,h.smooth,h.reference,h.constant,h.size,h.value,h.first,h.second_error⟩

variable [FiniteDimensional ℝ F]

theorem actual_eq {w : F} {C : ℝ}
    (h : Tube P Q c b (radius N M*s^4) (N/s^4) M ε) (hw : P w = b)
    (hclose : ‖w-c‖ ≤ C*s^5) (hs : C*s ≤ radius N M) :
    w = pick P c b (radius N M*s^4) := by
  apply h.solution.2.2 w _ hw
  rw [mem_closedBall,dist_eq_norm]
  exact hclose.trans (by linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ s^4 by positivity)])

theorem identify {w u : F} {C : ℝ}
    (h : Tube P Q c b (radius N M*s^4) (N/s^4) M ε) (hw : P w = b)
    (h₁ : ‖w-u‖ ≤ C*s^9) (h₂ : ‖c-u‖ ≤ C*s^5)
    (hc : 0 ≤ C) (hs : 0 < s) (hs' : s ≤ 1) (hr : 2*C*s ≤ radius N M) :
    w = pick P c b (radius N M*s^4) := by
  apply actual_eq h hw _ hr
  have hd : ‖u-c‖ ≤ C*s^5 := by rw [norm_sub_rev]; exact h₂
  have hv := h₁.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hs.le hs' (by decide : (5:ℕ) ≤ 9)) hc)
  linarith only [norm_sub_le_norm_sub_add_norm_sub w u c,hv,hd]

#print axioms Defect.scaled
#print axioms identify
end Closing.PerturbImplicit

