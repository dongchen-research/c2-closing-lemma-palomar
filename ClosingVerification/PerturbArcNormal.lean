module

public import ClosingVerification.PerturbArcBox
public import ClosingVerification.PerturbRowsLow

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Normalized comparison on scalar intervals. -/
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace Closing.PerturbArc
open Angular Fold.Nominal DigitsReal
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {Δ s U V t C τ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {z : Direction} {φ : Switch.Params}

def low (a : Arc d i j) (s U V : ℝ) (E J : ℝ → ℝ) : ℝ → ℝ :=
  fun w => out a s U V (E w) (J w) w

structure Normal (a : Arc d i j) (s U V C τ : ℝ) (z : Direction) (φ : Switch.Params)
    (E J : ℝ → ℝ) : Prop where
  position : ∀ w, |w-digit j| ≤ τ → ScalarBounds E w C
  shift : ∀ w, |w-digit j| ≤ τ → ScalarBounds J w C
  location : ∀ w, |w-digit j| ≤ τ → |E w - (w-digit j-s*U/width i.castSucc)| ≤ C*s^4
  variation : ∀ w, |w-digit j| ≤ τ → |J w - response d i j z φ| ≤ C * (s + |w-digit j|)
  read : ∀ w, |w-digit j| ≤ τ → ∃ x,
      Reading d i z φ s U V w (low a s U V E J w) x ∧
      ‖x - nominal a z.val (E w)‖ ≤ C*s^9

theorem unit_div (i : Fin 4) (hu : |U| ≤ 1) : |U / width i| ≤ 1 := by
  have h := (Tuning.width_bounds i).1
  rw [abs_div,abs_of_pos (by linarith : 0 < width i),div_le_iff₀ (by linarith : 0 < width i)]
  linarith

theorem input_dist (p : Param) (hs : 0 ≤ s) (hu : |U| ≤ 1) (i : Fin 3) (j : Fin 4) (w : ℝ) :
    dist (input i j p s U w) (source p) ≤ s + |w-digit j| := by
  simp only [input,source,Prod.dist_eq,dist_self,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hs]
  refine max_le (by positivity) (max_le (by linarith [abs_nonneg (w-digit j)]) ?_)
  rw [mul_div_assoc]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hs,add_comm]
  exact add_le_add (mul_le_of_le_one_right hs (unit_div _ hu)) le_rfl

theorem of_box (a : Arc d i j) (h : Box a t C (z,φ)) (ht : 0 < t)
    (hc : 1 ≤ C) (hs : 0 < s) (hs' : s ≤ t/2) (hu : |U| ≤ 1) (V : ℝ) :
    ∃ E J, Normal a s U V C (t/2) z φ E J := by
  obtain ⟨R,f,hf⟩ := h
  let p : Param := (z.val,φ)
  change ∀ q, dist q (source p) ≤ t → Region a R f q ∧ expense i j R f q ≤ C at hf
  let I := input i j p s U
  have hi : ContDiff ℝ 2 I := by unfold I input; fun_prop
  have hd := input_derivative i j p s U
  have hb (w : ℝ) (hw : |w-digit j| ≤ t/2) : dist (I w) (source p) ≤ t :=
    (input_dist p hs.le hu i j w).trans (by linarith)
  have h₀ : residual a R (source p,f (source p)) = 0 :=
    (hf _ (by rw [dist_self]; exact ht.le)).1.solved
  have hj (q : Input) (hq : dist q (source p) ≤ t) :
      cost (displacement i R f) q ≤ C := by
    have h₁ := (hf q hq).2
    unfold expense at h₁
    linarith [cost_nonneg (position f) q,abs_nonneg (offset i j R f q),
      norm_nonneg (correction R q.1 (f q).2)]
  refine ⟨position f ∘ I,displacement i R f ∘ I,?_,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨h₁,h₂⟩ := hf (I w) (hb w hw)
    refine scalar_bounds hi hd h₁.pos ?_
    unfold expense at h₂
    linarith [cost_nonneg (displacement i R f) (I w),abs_nonneg (offset i j R f (I w)),
      norm_nonneg (correction R (I w).1 (f (I w)).2)]
  · intro w hw
    exact scalar_bounds hi hd (hf _ (hb w hw)).1.shift (hj _ (hb w hw))
  · intro w hw
    obtain ⟨h₁,h₂⟩ := hf (I w) (hb w hw)
    have ho : |offset i j R f (I w)| ≤ C := by
      unfold expense at h₂
      linarith [cost_nonneg (position f) (I w),cost_nonneg (displacement i R f) (I w),
        norm_nonneg (correction R (I w).1 (f (I w)).2)]
    change |(f (I w)).1 - (I w).2.2| ≤ _
    rw [first_relation a h₁.solved,add_sub_cancel_left,abs_mul,mul_comm]
    change _ * |s^4| ≤ _
    rw [abs_of_nonneg (by positivity : 0 ≤ s^4)]
    exact mul_le_mul_of_nonneg_right ho (by positivity)
  · intro w hw
    let g := displacement i R f
    have hd' (q : Input) (hq : q ∈ Metric.closedBall (source p) t) :
        ‖fderiv ℝ g q‖ ≤ C := by
      have hm := hj q hq
      unfold cost at hm
      change |g q| + ‖fderiv ℝ g q‖ + |diffW g q| + |diffW (diffW g) q| ≤ _ at hm
      linarith [abs_nonneg (g q),abs_nonneg (diffW g q),abs_nonneg (diffW (diffW g) q)]
    have hm := (convex_closedBall (source p) t).norm_image_sub_le_of_norm_fderiv_le
      (f := g) (fun q hq => (hf q hq).1.shift.differentiableAt (by norm_num)) hd'
      (Metric.mem_closedBall_self ht.le) (show I w ∈ Metric.closedBall (source p) t from hb w hw)
    rw [Real.norm_eq_abs,← dist_eq_norm] at hm
    have hr : g (source p) = response d i j z φ := response_eq a z φ h₀
    rw [hr] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (input_dist p hs.le hu i j w) (by linarith))
  · intro w hw
    obtain ⟨h₁,h₂⟩ := hf (I w) (hb w hw)
    refine ⟨branch a R f (I w),readings a z φ s U V w _ rfl h₁.solved h₁.oval,?_⟩
    have ht' : ‖correction R (I w).1 (f (I w)).2‖ ≤ C := by
      unfold expense at h₂
      linarith [cost_nonneg (position f) (I w),cost_nonneg (displacement i R f) (I w),
        abs_nonneg (offset i j R f (I w))]
    change ‖nominal a z.val (f (I w)).1 + s^9 • correction R (I w).1 (f (I w)).2 -
        nominal a z.val (f (I w)).1‖ ≤ _
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < s^9),mul_comm]
    exact mul_le_mul_of_nonneg_right ht' (by positivity)

#print axioms of_box
end Closing.PerturbArc
