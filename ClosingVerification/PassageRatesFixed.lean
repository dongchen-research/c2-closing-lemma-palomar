module

public import ClosingVerification.SaddleModel
public import ClosingVerification.PassageNormal

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! The rate of the whole unstable inverse is the reciprocal
of the weak scalar rate. -/
noncomputable section
namespace Closing.Local.Split
open Filter Topology Angular Saddle Saddle.GraphGrowth Passage
open scoped NNReal
set_option maxHeartbeats 1600000
variable {P X W : Type} [TopologicalSpace P] {p : P}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem close_fast [CompleteSpace W] {J : P → W →L[ℝ] W} {N : W ≃L[ℝ] W} (hj : ContinuousAt J p)
    (h₀ : J p = N.toContinuousLinearMap) {σ : ℝ} (hσ : ‖N.symm.toContinuousLinearMap‖ < σ) :
    ∀ᶠ q in 𝓝 p, ∃ M : W ≃L[ℝ] W, J q = M.toContinuousLinearMap ∧
      ‖M.symm.toContinuousLinearMap‖ < σ := by
  have hi : (J p).IsInvertible := ⟨N,h₀.symm⟩
  have hc : ContinuousAt (fun q => (J q).inverse) p :=
    (show ContDiffAt ℝ 1 ContinuousLinearMap.inverse (J p) from
      hi.contDiffAt_map_inverse).continuousAt.comp hj
  have hb : ‖(J p).inverse‖ < σ := by rw [h₀]; simpa using hσ
  filter_upwards [hj.eventually hi.eventually_nhds,hc.norm.eventually (gt_mem_nhds hb)]
    with q hq ht
  obtain ⟨M,hm⟩ := hq
  change ‖(J q).inverse‖ < σ at ht
  rw [← hm] at ht
  exact ⟨M,hm.symm,by simpa using ht⟩

variable {β A : ℝ} (O : X ≃ₗᵢ[ℝ] X) (D : Y →L[ℝ] Y) (M : W ≃L[ℝ] W)

def contracting (β : ℝ) : (X × Y) →L[ℝ] (X × Y) :=
  ((-β) • O.toContinuousLinearEquiv.toContinuousLinearMap).prodMap D

def expanding (ha : 0 < A) : (ℝ × W) ≃L[ℝ] (ℝ × W) :=
  (multiple (neg_ne_zero.mpr ha.ne') (LinearIsometryEquiv.refl ℝ ℝ)).prodCongr M

theorem contracting_bound (hb : 0 < β) (hd : ‖D‖ ≤ β) :
    ‖contracting O D β‖ ≤ β := by
  apply ContinuousLinearMap.opNorm_le_bound _ hb.le
  intro x
  change ‖((-β) • O x.1,D x.2)‖ ≤ _
  rw [Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hb,O.norm_map]
  exact max_le (mul_le_mul_of_nonneg_left (norm_fst_le x) hb.le)
    ((D.le_of_opNorm_le hd _).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) hb.le))

theorem expanding_bound (ha : 0 < A) (hm : ‖M.symm.toContinuousLinearMap‖ ≤ A⁻¹) :
    ‖(expanding M ha).symm.toContinuousLinearMap‖ ≤ A⁻¹ := by
  have h := (norm_multiple (neg_ne_zero.mpr ha.ne') (LinearIsometryEquiv.refl ℝ ℝ)).2
  rw [abs_neg,abs_of_pos ha] at h
  have he (a : ℝ ≃L[ℝ] ℝ) (b : W ≃L[ℝ] W) :
      (a.prodCongr b).symm = a.symm.prodCongr b.symm := by ext <;> rfl
  rw [expanding,he]
  exact prod_bound h hm

variable {ε : ℝ≥0}

theorem of_flat {u : Space X Y ℝ W → Space X Y ℝ W}
    (hc : Centered u ε) (hf : FlatPlanes u)
    (ha : 0 < A) (hb : 0 < β) (hd : ‖D‖ ≤ β)
    (hm : ‖M.symm.toContinuousLinearMap‖ ≤ A⁻¹)
    {q : ℝ} (ha' : A⁻¹ ≤ q) (hb' : β ≤ q) (hg : q + 2*ε < 1) :
    Blocks (contracting O D β) (expanding M ha).symm.toContinuousLinearMap
      (fun x => (u x).1) (fun x => (u x).2) A⁻¹ β q ε := by
  obtain ⟨hs,hu,ps,pu⟩ := hc.halves hf.s hf.u
  exact ⟨inv_pos.mpr ha,hb,contracting_bound O D hb hd,expanding_bound M ha hm,
    ha',hb',ε.coe_nonneg,hg,hs,hu,ps,pu⟩

#print axioms close_fast
#print axioms of_flat
end Closing.Local.Split
