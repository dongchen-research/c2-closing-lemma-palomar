module

public import ClosingVerification.PreparedSaddle
public import ClosingVerification.LocalSplits

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Application of the saddle theorem to the two concrete orientations. -/
noncomputable section
namespace Closing.Local.Split
open Filter Topology Escape Angular Saddle Saddle.GraphGrowth
set_option maxHeartbeats 1600000

variable {P : Type} [TopologicalSpace P] {p : P}
variable {r : Rates}

structure Separated (r : Rates) : Prop where
  b : r.b < 1
  a : 1 < r.a
  lam : r.lam < r.b^2
  sig : r.σ < (r.a⁻¹)^2
  le : r.lam ≤ r.σ

variable {V L T Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace V] [CompleteSpace L]
    [CompleteSpace T] [CompleteSpace Z]

def Prepared (p : P) (f : P → Space V L T Z → Space V L T Z)
    (e : P → Space V L T Z ≃ Space V L T Z) : Prop :=
  ∃ (B : P → V →L[ℝ] V) (D : P → L →L[ℝ] L) (A : P → T →L[ℝ] T) (J : P → Z →L[ℝ] Z),
    Coordinates p e ∧ ContinuousAt B p ∧ ContinuousAt D p ∧
    ContinuousAt A p ∧ ContinuousAt J p ∧
    ∀ᶠ q in 𝓝 p, let g := fun x => e q (f q ((e q).symm x));
                  Invariant g ∧ g 0 = 0 ∧
                  Decomposition (fderiv ℝ g 0) (B q) 0 (D q) (A q) (J q)

theorem prepare (h : Separated r) (O : V ≃ₗᵢ[ℝ] V) (I : L ≃ₗᵢ[ℝ] L)
    (N : Z ≃L[ℝ] Z) (hn : ‖N.symm.toContinuousLinearMap‖ ≤ r.σ)
    {R : P → Space V L ℝ Z → Space V L ℝ Z} (hr : Vanishes p R) :
    let G := ((multiple (neg_ne_zero.mpr r.hb.ne') O).prodCongr
      (multiple r.hl.ne' I)).prodCongr ((scalar r).prodCongr N)
    ∃ e, Prepared p (fun q x => G x + R q x) e := by
  obtain ⟨hb,hb'⟩ := norm_multiple (neg_ne_zero.mpr r.hb.ne') O
  obtain ⟨ha,ha'⟩ := norm_multiple (neg_ne_zero.mpr r.ha.ne') (LinearIsometryEquiv.refl ℝ ℝ)
  obtain ⟨hd,_⟩ := norm_multiple r.hl.ne' I
  rw [abs_neg,abs_of_pos r.hb] at hb hb'
  rw [abs_neg,abs_of_pos r.ha] at ha ha'
  rw [abs_of_pos r.hl] at hd
  exact prepared (multiple (neg_ne_zero.mpr r.hb.ne') O) (multiple r.hl.ne' I) (scalar r) N r.hb h.b (inv_pos.mpr r.ha)
    (inv_lt_one_of_one_lt₀ h.a) h.lam h.sig hb hb' (by rw [inv_inv]; exact ha) ha' hd hn R hr

theorem fast {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (h : Separated r) (O : X ≃ₗᵢ[ℝ] X) (I : W ≃ₗᵢ[ℝ] W) :
    ‖((multiple (inv_ne_zero r.hσ.ne') O).prodCongr
      (multiple (inv_ne_zero r.hl.ne') I)).symm.toContinuousLinearMap‖ ≤ r.σ := by
  have h₁ := (norm_multiple (inv_ne_zero r.hσ.ne') O).2
  have h₂ := (norm_multiple (inv_ne_zero r.hl.ne') I).2
  rw [abs_inv,abs_of_pos r.hσ,inv_inv] at h₁
  rw [abs_inv,abs_of_pos r.hl,inv_inv] at h₂
  have he (A : X ≃L[ℝ] X) (B : W ≃L[ℝ] W) :
      (A.prodCongr B).symm = A.symm.prodCongr B.symm := by ext <;> rfl
  rw [he]; exact prod_bound h₁ (h₂.trans h.le)

theorem prepareP (h : Separated r) {R : P → Model → Model} (hr : Vanishes p R) :
    ∃ e, Prepared p (fun q x => atP (r.P (atP.symm x) + R q (atP.symm x))) e := by
  have he : (fun q x => atP (r.P (atP.symm x) + R q (atP.symm x))) =
      (fun q x => diagP r x + atP (R q (atP.symm x))) := by
    funext q x; rw [map_add,stepP,atP.apply_symm_apply]
  rw [he]
  exact prepare h (LinearIsometryEquiv.refl ℝ ℝ) (reflection 11) (fastP r)
    (fast h (reflection 1) (LinearIsometryEquiv.refl ℝ Y))
    ((hr.pre atP.symm.toContinuousLinearMap).post atP.toContinuousLinearMap)

theorem prepareQ (h : Separated r) {R : P → Model → Model} (hr : Vanishes p R) :
    ∃ e, Prepared p (fun q x => atQ (r.invQ (atQ.symm x) + R q (atQ.symm x))) e := by
  have he : (fun q x => atQ (r.invQ (atQ.symm x) + R q (atQ.symm x))) =
      (fun q x => diagQ r x + atQ (R q (atQ.symm x))) := by
    funext q x; rw [map_add,stepQ,atQ.apply_symm_apply]
  rw [he]
  exact prepare h EuclideanClock.turn (LinearIsometryEquiv.refl ℝ Y) (fastQ r)
    (fast h (LinearIsometryEquiv.refl ℝ ℝ) (reflection 11))
    ((hr.pre atQ.symm.toContinuousLinearMap).post atQ.toContinuousLinearMap)

#print axioms prepareP
#print axioms prepareQ
end Closing.Local.Split
