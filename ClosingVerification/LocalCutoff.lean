module

public import ClosingVerification.LocalConstruction

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! A compactly supported parameter multiplier and the finite and
equatorial formulas for the switch. Only the last block is rescaled
in the transition between the two formulas. -/
noncomputable section
open scoped ContDiff NNReal
open Function Set Filter Topology
namespace Closing.Local
open Angular Global
namespace Cutoff

def scale (τ : ℝ) (w : Block) : Block := (w.1,w.2.1,w.2.2.1,τ • w.2.2.2)

theorem scale_smooth : ContDiff ℝ ∞ (fun p : ℝ × Block => scale p.1 p.2) := by
  unfold scale
  fun_prop

theorem scale_smul (τ a : ℝ) (v : Block) : scale τ (a • v) = a • scale τ v := by
  simp only [scale,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,smul_comm τ a]

theorem scale_ne {τ : ℝ} (ht : 0 < τ) {x : Block} (hx : x ≠ 0) : scale τ x ≠ 0 := by
  have h : scale τ⁻¹ (scale τ x) = x := by simp [scale,inv_smul_smul₀ ht.ne']
  intro he
  rw [he] at h
  exact hx (h.symm.trans (show scale τ⁻¹ 0 = 0 from Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (smul_zero _)))))

theorem bound {A : Set Model} (ha : IsCompact A) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ A, ∀ τ ∈ Icc (0:ℝ) 1, ‖pack (scale τ (rawBlock false x))‖ ≤ D := by
  have hc : Continuous (fun z : ℝ × Model => pack (scale z.1 (rawBlock false z.2))) := by
    apply smooth_pack.continuous.comp
    unfold scale rawBlock
    simp only [Bool.false_eq_true,ite_false]
    fun_prop
  obtain ⟨d,hd⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod ha).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max 1 d,le_max_left _ _,fun x hx t ht => (hd (t,x) ⟨ht,hx⟩).trans (le_max_right _ _)⟩

theorem multiplier (C : Collar) :
    ∃ (β : Param → ℝ) (K : Set Param), ContDiff ℝ ∞ β ∧ IsCompact K ∧
      (∀ p ∉ K, β p = 0) ∧ (∀ x, β (x,0) = 0) ∧ (∀ x ∈ C.K, β (x,1) = 1) := by
  have h := C.compact.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨s,hs,hi,_,hc⟩ := exists_open_between_and_isCompact_closure h isOpen_univ (subset_univ _)
  obtain ⟨f,hf,_,hsf,h₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hs h.isClosed hi
  refine ⟨fun p => p.2*f p,closure s,contDiff_snd.mul hf,hc,?_,by simp,?_⟩
  · intro p hp
    have he : f p = 0 := notMem_support.mp (by rw [hsf]; exact fun h' => hp (subset_closure h'))
    simp [he]
  · intro x hx
    simp only [one_mul]
    exact (h₁ _).mp ⟨hx,zero_le_one,le_rfl⟩

def front (s : Formulas) (β : Param → ℝ) (p : Param) (x : Block) : Y :=
  let a := baseRead false p.1
  β p • Gph s.B s.r (a.1,flip (a.2 - (16:ℝ) • e),x.2.1,x.2.2.1)

def rim (s : Formulas) (β : Param → ℝ) (D : ℝ) (p : Param) (x : Block) : Y :=
  (β p * D) • Gph s.B s.r (0,0,x.2.1,x.2.2.1)

theorem smooth_read : ContDiff ℝ ∞ (baseRead false) := by
  change ContDiff ℝ ∞ (fun p : Base => (2-p 0,flip ((32:ℝ) • tail p.ofLp)))
  refine ContDiff.prodMk (by fun_prop) (smooth_flip.comp ?_)
  unfold tail
  fun_prop

theorem front_smooth (s : Formulas) {β : Param → ℝ} (hb : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (fun a : Param × Block => front s β a.1 a.2) := by
  unfold front
  have ht := smooth_read
  have ht' := smooth_flip (n := 1)
  refine (hb.comp contDiff_fst).smul ((Gph_smooth _ _).comp ?_)
  fun_prop

theorem rim_smooth (s : Formulas) {β : Param → ℝ} (hb : ContDiff ℝ ∞ β) (D : ℝ) :
    ContDiff ℝ ∞ (fun a : Param × Block => rim s β D a.1 a.2) := by
  unfold rim
  refine ((hb.comp contDiff_fst).mul contDiff_const).smul ((Gph_smooth _ _).comp ?_)
  fun_prop

theorem front_eq (s : Formulas) {β : Param → ℝ} (x : Model) (τ : ℝ)
    (hb : β (basePos false x,1) = 1) :
    front s β (basePos false x,1) (scale τ (rawBlock false x)) =
      Gph s.B s.r (x.1.1,flip (x.1.2.1 - (16:ℝ) • e),x.1.2.2) := by
  unfold front
  rw [hb,one_smul]
  simp only [basePos,base_inverse,scale,rawBlock,Bool.false_eq_true,ite_false]

end Cutoff
end Closing.Local
