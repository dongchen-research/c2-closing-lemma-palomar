module

public import ClosingVerification.PerturbImplicitLift

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The augmented comparison residual, its uniform normal inverse, and
the physical input identity on the desingularized branch. -/
noncomputable section
open Filter Set Topology
namespace Closing.PerturbImplicit
open Angular Fold.Nominal PerturbArc LinkRound
set_option maxHeartbeats 1350000
variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {s t C M N U V w v : ℝ} {z : Direction} {φ : Switch.Params}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def inverseCost (A : E →L[ℝ] Angular.V) (H : Angular.V →L[ℝ] F) (N : ℝ) : ℝ :=
  (1+‖H‖)*(N*(1+‖A‖))

theorem inverse_ge (A : E →L[ℝ] Angular.V) (H : Angular.V →L[ℝ] F) (hn : 1 ≤ N) :
    1 ≤ inverseCost A H N :=
  one_le_mul_of_one_le_of_one_le (by simp) (one_le_mul_of_one_le_of_one_le hn (by simp))

theorem full_inverse {q : Angular.V} (A : E →L[ℝ] Angular.V) (H : Angular.V →L[ℝ] F)
    (b : Angular.V) (y : E) (a : F) (hs : 0 < s) (hs' : s ≤ 1) (hn : 1 ≤ N)
    (hi : ∀ v, ‖v‖ ≤ N/s^4 * ‖measuredAt d q φ s v‖) (v : Joint E F) :
    ‖v‖ ≤ inverseCost A H N/s^4 * ‖fderiv ℝ (full d φ s A H b) (y,q,a) v‖ := by
  rw [full_derivative,fullD_apply]
  let J := pack (measuredAt d q φ s v.2.1)
  let R := ‖(v.1,J + A v.1,v.2.2 - H v.2.1)‖
  let K := N / s^4 * (1+‖A‖)
  have hr : 0 ≤ R := norm_nonneg _
  have hk : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    ((one_le_div (by positivity : 0 < s^4)).mpr ((pow_le_one₀ hs.le hs').trans hn)) (by simp)
  have hh : 1 ≤ 1+‖H‖ := by simp
  have h₀ : ‖v.1‖ ≤ R := le_max_left _ _
  have h₁ : ‖J + A v.1‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : ‖v.2.2 - H v.2.1‖ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hp : ‖J‖ ≤ (1+‖A‖)*R := by
    have hq := norm_le_norm_sub_add J (-(A v.1))
    rw [sub_neg_eq_add,norm_neg] at hq
    linarith only [hq,h₁,(A.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _))]
  have hq : ‖v.2.1‖ ≤ K*R := by
    have hN : 0 < N := by linarith
    rw [show K = N/s^4*(1+‖A‖) from rfl,mul_assoc]
    exact (hi _).trans (mul_le_mul_of_nonneg_left ((dominates _).trans hp) (by positivity))
  have hl : R ≤ K*R := le_mul_of_one_le_left hr hk
  have ht : K*R ≤ (1+‖H‖)*K*R := by
    rw [mul_assoc (1+‖H‖) K]
    exact le_mul_of_one_le_left (hr.trans hl) hh
  change ‖v‖ ≤ inverseCost A H N/s^4 * R
  rw [show inverseCost A H N/s^4 = (1+‖H‖)*K by unfold inverseCost K; ring]
  rw [Prod.norm_def,Prod.norm_def]
  refine max_le (h₀.trans (hl.trans ht)) (max_le (hq.trans ht) ?_)
  have hm := (H.le_opNorm _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
  linarith only [norm_le_norm_sub_add v.2.2 (H v.2.1),h₂,hm,hl]

def load (L : E →L[ℝ] ℝ) : E →L[ℝ] Angular.V :=
  pack.comp ((-L).prod (0 : E →L[ℝ] ℝ × Clock × Y))

def bias (s U : ℝ) (z : Direction) (φ : Switch.Params) :=
  pack (s^5*U,-1,-((1+s^9*φ.2.2) • z.val),s^9 • φ.1)

def keep : E →L[ℝ] Joint E F := ContinuousLinearMap.inl ℝ E (Angular.V × F)

theorem keep_size : ‖(keep : E →L[ℝ] Joint E F)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(x,(0:Angular.V × F))‖ ≤ _
  simp [Prod.norm_def]

theorem full_reading {q : Angular.V} (L : E →L[ℝ] ℝ) (H : Angular.V →L[ℝ] F)
    (y : E) (h : Reading d i z φ s U V w v q)
    (hy : L y = (1-s^4)*DigitsReal.digit i.castSucc + s^4*DigitsReal.width i.castSucc*w) :
    full d φ s (load L) H (bias s U z φ) (y,q,H q) = keep y := by
  have he : linearPart d φ s q =
      pack ((1-s^4)*(X q+s^4*Xone q),q.1,q.2.1,s^9 • d.ι φ.2.1 q) := rfl
  have he' : embed (d.system.G q) = pack (0,0,0,d.system.G q) := rfl
  have he'' : load L y = pack (-L y,0,0,0) := rfl
  change (y,linearPart d φ s q + embed (d.system.G q) + load L y + bias s U z φ,H q-H q) =
    (y,(0:Angular.V),(0:F))
  rw [he,he',he'',bias,sub_self]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  dsimp only
  rw [← map_add,← map_add,← map_add,← map_zero pack]
  apply congrArg pack
  simp only [Prod.mk_add_mk,add_zero,zero_add]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change (1-s^4)*(Local.X₀ q+s^4*Local.X₁ q) + -L y + s^5*U = 0
    linarith only [h.first,hy]
  · change q.1 + -1 = 0
    rw [h.clock.1,add_neg_cancel]
  · change q.2.1 + -((1+s^9*φ.2.2) • z.val) = 0
    rw [h.clock.2,add_neg_cancel]
  · change s^9 • d.ι φ.2.1 q + d.system.G q + s^9 • φ.1 = 0
    have hs := h.solved
    rw [smul_add] at hs
    exact (show s^9 • d.ι φ.2.1 q + d.system.G q + s^9 • φ.1 =
      d.system.G q + (s^9 • φ.1 + s^9 • d.ι φ.2.1 q) by abel).trans hs

#print axioms full_reading
#print axioms full_inverse
end Closing.PerturbImplicit

