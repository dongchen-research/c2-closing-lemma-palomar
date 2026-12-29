module

public import ClosingVerification.ExponentChartsCell

@[expose] public section
/-! The cell parametrization describes the tangent graph of a passage, including
at the boundary of any branch. -/
noncomputable section
open Set Filter Topology
namespace Closing.Fold.Exponent
open Local Global Angular Nominal Tuning LinkRound
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
variable {Δ b R s σ l δ t : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {p : Rect s}
variable (u : Rows.Plan m) (X : Rows.State) (n : ℕ) (i : Fin 3)
  (g : Arguments → Ends)

theorem initial_eq (p : Rect s) (w : Arguments) :
    (m.f p).step 0 (readMark m.r (s^4) u.t (initial u p X n i g w)) =
      Family.Pend (s^4) u.t n w.1 (g w).2.2 (u.DR X n i.castSucc w.2.1) := by
  change (m.f p).step 0 (readMark (m.f p).rates (m.f p).r _ _) = _
  rw [readMark_step]
  have ht := u.tpos
  have hs := m.r.hσ
  have hl := m.r.hl
  have hh := (rectangle m.scale p).1
  let D := u.DR X n i.castSucc w.2.1
  change ((1+m.r.σ*(u.t*((D.1-1)/(m.r.σ*u.t))),
    u.t • (u.t^n • (g w).2.2.1),
    s^4*(1-p.val.1)-(1+p.val.2)*(s^4*((1-p.val.1-(s^4)^n*(1-w.1))/(1+p.val.2))),
    u.t • (u.t^n • (g w).2.2.2)),m.r.lam • (u.t • ((m.r.lam*u.t)⁻¹ • D.2))) = _
  simp only [Family.Pend,Prod.mk.injEq,← mul_smul,pow_succ']
  refine ⟨⟨?_, trivial,?_,trivial⟩,?_⟩
  · change 1+m.r.σ*(u.t*((D.1-1)/(m.r.σ*u.t))) = D.1
    field_simp
    ring
  · field_simp
    ring
  · rw [← mul_assoc,mul_inv_cancel₀ (mul_pos hl ht).ne',one_smul]

theorem terminal_eq (w : Arguments) :
    readMark m.r (s^4) u.t (terminal u X n i g w) =
      Family.Qend (s^4) u.t n (g w).1 (g w).2.1 (u.DL X n i.succ w.2.2) := by
  have ht := u.tpos
  have hs := m.r.hσ
  have hl := m.r.hl
  simp only [readMark,terminal,Family.Qend,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    ← mul_smul,pow_succ',← mul_assoc,mul_inv_cancel₀ (mul_pos hs ht).ne',
    mul_inv_cancel₀ (mul_pos hl ht).ne',one_smul,sub_add_cancel]

theorem start_diff (p : Rect s) {w : Arguments} (hg : DifferentiableAt ℝ g w) :
    DifferentiableAt ℝ (initial u p X n i g) w := by
  unfold initial Rows.Plan.DR
  dsimp only
  fun_prop

theorem end_diff {w : Arguments} (hg : DifferentiableAt ℝ g w) :
    DifferentiableAt ℝ (terminal u X n i g) w := by
  unfold terminal Rows.Plan.DL
  dsimp only
  fun_prop

theorem cell_ident (p : Rect s) (w : Arguments)
    (h : m.CellEquation n u.t (u.DL X n i.succ) (u.DR X n i.castSucc) w (g w)) :
    unreadMark m.r (s^4) u.t (m.legReturn p n (readMark m.r (s^4) u.t (initial u p X n i g w))) =
      terminal u X n i g w := by
  have hq : Function.LeftInverse m.r.Q m.r.invQ := fun z => m.r.qMap.apply_symm_apply z
  simp only [Family.legReturn, Function.comp_apply,initial_eq]
  change unreadMark m.r (s^4) u.t
    (m.r.Q^[n+1] (Local.switch (Gph d.B (s^4))
      (m.r.P^[n+1] (Family.Pend (s^4) u.t n w.1 (g w).2.2 (u.DR X n i.castSucc w.2.1))))) = _
  unfold Family.CellEquation at h
  rw [h,hq.iterate _ _,← terminal_eq u X n i g w]
  exact unread_read (pow_pos m.scale.pos _).ne' u.tpos.ne' _

theorem graph_eq {j : Fin 4} {w : Arguments}
    (hcell : ∀ v, OnBranch (s^4) i j v →
      m.CellEquation n u.t (u.DL X n i.succ) (u.DR X n i.castSucc) v (g v))
    (hw : OnBranch (s^4) i j w)
    (hg : DifferentiableAt ℝ g w)
    (hp : m.Passage p n (readMark m.r (s^4) u.t (initial u p X n i g w))
      (readMark m.r (s^4) u.t (terminal u X n i g w))) :
    (fderiv ℝ (coord m.r (s^4) u.t (m.member p).stage.map (Unfold.gap n))
      (initial u p X n i g w)).comp (fderiv ℝ (initial u p X n i g) w) =
    fderiv ℝ (terminal u X n i g) w := by
  let H := unreadMark m.r (s^4) u.t ∘ m.legReturn p n ∘ readMark m.r (s^4) u.t
  let F := initial u p X n i g
  let G := terminal u X n i g
  have hh : DifferentiableAt ℝ H (F w) :=
    ((unread_smooth _ _ _).differentiable (by simp) _).comp _
      ((m.passage_lift p hp).diff.comp _ ((read_smooth _ _ _).differentiable (by simp) _))
  have hf : DifferentiableAt ℝ F w := start_diff u X n i g p hg
  have hv : DifferentiableAt ℝ G w := end_diff u X n i g hg
  have he : EqOn G (H ∘ F) {v | OnBranch (s^4) i j v} :=
    fun v h => (cell_ident u X n i g p v (hcell v h)).symm
  have hu := branch_ud (pow_pos m.scale.pos 4) i j w hw
  have hd := (hh.comp w hf).hasFDerivAt.hasFDerivWithinAt.congr he (he hw)
  rw [coord_passage hp,← fderiv_comp w hh hf]
  exact (hd.fderivWithin hu).symm.trans (hv.fderivWithin hu)

theorem onto_initial {r t h : ℝ} {A B T : Ends →L[ℝ] Ends}
    (hr : 0 < r) (n : ℕ) (he : T.comp A = B)
    (hc : ∀ v, Cross r t h n (A v) (B v) v (g v)) :
    Function.Surjective A := by
  suffices hi : Function.Injective A from
    LinearMap.surjective_of_injective (f := A.toLinearMap) hi
  have hz (v : Ends) (ha : A v = 0) : v = 0 := by
    have hb : B v = 0 := by rw [← he,ContinuousLinearMap.comp_apply,ha,map_zero]
    have h₁ := (hc v).weak
    have h₂ := (hc v).past
    have h₃ := (hc v).future
    rw [ha] at h₁ h₂
    rw [hb] at h₃
    have hs := pow_pos hr n
    have hd : v.1 = 0 := (mul_eq_zero.mp (h₁.trans (mul_zero _))).resolve_left hs.ne'
    have hl : v.2.1 = 0 := by
      apply norm_le_zero_iff.mp
      apply le_of_mul_le_mul_left _ hs
      rw [mul_zero]
      exact (by simpa using h₂ : r^n * ‖v.2.1‖ ≤ 0)
    have hu : v.2.2 = 0 := by
      apply norm_le_zero_iff.mp
      apply le_of_mul_le_mul_left _ hs
      rw [mul_zero]
      exact (by simpa using h₃ : r^n * ‖v.2.2‖ ≤ 0)
    exact Prod.ext hd (Prod.ext hl hu)
  intro x y hxy
  exact sub_eq_zero.mp (hz (x-y) (by rw [map_sub,hxy,sub_self]))

variable (hp : u.InBox p) (hb : SwitchBound d R)

theorem gap_data (j : Fin 4) (x : Domain (RoundBox.box (s^4)) i.castSucc)
    (y : Domain (RoundBox.box (s^4)) i.succ)
    (hj : ((u.system hp).level.row n j).joined i x y) :
    let X := u.state p.val n
    let g := u.cells X n j i
    let w : Arguments := (X.F x,X.R x,X.L y)
    OnBranch (s^4) i j w ∧
    initial u p X n i g w = (u.system hp).tree.last n i.castSucc x ∧
    terminal u X n i g w = (u.system hp).tree.first n i.succ y := by
  intro X g w
  obtain ⟨_,_,hw,he⟩ := hj
  change g w = (y.val.1,y.val.2.1,x.val.2.2) at he
  have hr := (pow_pos m.scale.pos 4).ne'
  have hin : Function.Injective (readMark m.r (s^4) u.t) :=
    (show Function.LeftInverse (unreadMark m.r (s^4) u.t)
      (readMark m.r (s^4) u.t) from unread_read hr u.tpos.ne').injective
  refine ⟨hw,hin ?_,hin ?_⟩
  · apply (m.f p).step 0 |>.injective
    refine (initial_eq u X n i g p w).trans ?_
    rw [he]
    exact ((u.system hp).last n i.castSucc x).symm
  · rw [terminal_eq u X n i g w,he]
    exact ((u.system hp).first n i.succ y).symm

#print axioms gap_data
#print axioms graph_eq
end Closing.Fold.Exponent

