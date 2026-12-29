module

public import ClosingVerification.ScaledSwitch

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! The nominal linear assignment to the sixteen auxiliary variables
has bounded operator norm as the radix tends to zero. -/
noncomputable section
open Filter Set Topology Function
open scoped ContDiff
namespace Closing.StripDomain
open Angular Local Local.Escape
set_option maxHeartbeats 1250000

theorem cons_linear {n : ℕ} (a b r : ℝ) (u v : Fin n → ℝ) :
    cons (a+r*b) (u+r • v) = cons a u + r • cons b v := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => simp

theorem physical_linear (r t : ℝ) (x y : Angular.V) :
    Local.physical r (x+t • y) = Local.physical r x + t • Local.physical r y := by
  simp only [Local.physical,PerturbArc.x_linear,PerturbArc.y_linear,Prod.mk_add_mk,Prod.smul_mk,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by ring) ?_))
  dsimp only
  rw [mul_add,← mul_assoc (1-r) t,mul_comm (1-r) t,mul_assoc t]
  exact cons_linear _ _ _ _ _

theorem aux_linear (r t : ℝ) (x y : Angular.V) :
    auxLinear r (x+t • y) = auxLinear r x + t • auxLinear r y := by
  simp only [auxLinear,physical_linear,Prod.mk_add_mk,Prod.smul_mk,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext (by ring) (cons_linear _ _ _ _ _))
  simp only [Local.flip,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [neg_add,← mul_neg]
  exact cons_linear _ _ _ _ _

def auxMap (r : ℝ) : Angular.V →L[ℝ] Aux :=
  LinearMap.toContinuousLinearMap {
    toFun := auxLinear r
    map_add' := fun x y => by simpa using aux_linear r 1 x y
    map_smul' := fun t x => by
      have h : auxLinear r 0 = 0 := by
        have h₀ := aux_linear r 1 0 0
        simpa using h₀.symm
      simpa [h] using aux_linear r t 0 x }

theorem aux_cont (r : ℝ) : Continuous (auxMap r) := (auxMap r).continuous

theorem family_smooth : ContDiff ℝ ∞ (fun p : ℝ × Angular.V => auxLinear p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × Angular.V => Local.physical p.1 p.2) := by
    unfold Local.physical
    refine ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (by fun_prop) (ContDiff.prodMk ?_
      (smooth_cons ?_ (smooth_tail (smooth_tail (by fun_prop))))))
    all_goals
      simp only [X₀,X₁,Y₀,Y₁,Quadrics.M₁,Quadrics.M₂]
      fun_prop
  exact ((smooth_flip.comp h.snd.fst).prodMk (contDiff_pi.mp h.snd.snd.snd 0)).prodMk
    (h.fst.neg.prodMk (smooth_cons h.snd.snd.fst (smooth_tail h.snd.snd.snd)))

theorem uniform_family {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (T : ℝ → E →L[ℝ] F) (ht : Continuous (fun x : ℝ × E => T x.1 x.2)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ r ∈ Icc (0:ℝ) 1, ‖T r‖ ≤ M := by
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0:E) 1)
  obtain ⟨M,hM⟩ := hc.bddAbove_image ht.norm.continuousOn
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro r hr
  have hm : 0 ≤ max 1 M := zero_le_one.trans (le_max_left _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ hm
  intro x
  by_cases he : x = 0
  · simp [he]
  have h₁ : 0 < ‖x‖ := norm_pos_iff.mpr he
  have hy : ‖x‖⁻¹ • x ∈ Metric.closedBall (0:E) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ h₁.ne']
  have hp : ‖T r (‖x‖⁻¹ • x)‖ ≤ M :=
    hM (mem_image_of_mem _ (show (r,‖x‖⁻¹ • x) ∈ Icc (0:ℝ) 1 ×ˢ
      Metric.closedBall (0:E) 1 from ⟨hr,hy⟩))
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ h₁] at hp
  rw [mul_comm]
  exact hp.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) h₁.le)

theorem auxMap_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ r ∈ Icc (0:ℝ) 1, ‖auxMap r‖ ≤ M :=
  uniform_family auxMap family_smooth.continuous

#print axioms auxMap_bound
end Closing.StripDomain
