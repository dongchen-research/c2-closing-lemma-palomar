module

public import ClosingVerification.FiberCone

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The switch estimate on rays of both signs. The southern hemisphere
uses only the homogeneous quadratic term of the interpolation. -/
noncomputable section
open Set
namespace Closing.Local.Escape
open Angular Global Cutoff

def Lower (R : ℝ) (S : Shear) (x : Base) : Prop :=
  ∀ (h : ℝ) (u : ℝ × Y) (l : Y), R*‖h‖ ≤ ‖u‖ → ‖l‖ ≤ 2*‖u‖ →
    4*‖u‖ ≤ ‖S.g (x,1) (h,u.1,u.2,l)‖

theorem northern {S : Shear} {y R h : ℝ} {z : Clock}
    (he : Expansion (onChart S y z) R) (hr : 0 < R)
    (hh' : 0 ≤ h) (u : ℝ × Y) (l : Y) (ht : R*‖h‖ ≤ ‖u‖) (hl : ‖l‖ ≤ 2*‖u‖) :
    4*‖u‖ ≤ ‖S.g (base false y z,1) (h,u.1,u.2,l)‖ := by
  rcases hh'.eq_or_lt with e | hh
  · rw [← e]
    exact equatorial_expansion he hr _ _ hl
  let p : Param := (base false y z,1)
  change 4*‖u‖ ≤ ‖S.g p _‖
  have hb : R ≤ ‖h⁻¹ • u‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),le_inv_mul_iff₀ hh]
    simpa only [Real.norm_eq_abs,abs_of_pos hh,mul_comm R] using ht
  have hl' : ‖h⁻¹ • l‖ ≤ 2*‖h⁻¹ • u‖ := by
    rw [norm_smul,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)
  have hv := he _ _ hb hl'
  have ht' : (h,u.1,u.2,l) = h • ((1,(h⁻¹ • u).1,(h⁻¹ • u).2,h⁻¹ • l) : Block) := by
    simp [Prod.smul_mk,smul_inv_smul₀ hh.ne',hh.ne']
  rw [ht',S.degree p h hh,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  apply le_trans _ (mul_le_mul_of_nonneg_left hv hh.le)
  rw [mul_left_comm h,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),
    ← mul_assoc h,mul_inv_cancel₀ hh.ne',one_mul]


theorem norm_all :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ τ ∈ Icc (0:ℝ) 1, ∀ (h t : ℝ) (W l : Y),
      0 < ‖(t,W)‖ → ‖h‖ ≤ ‖(t,W)‖ → ‖l‖ ≤ 2*‖(t,W)‖ →
      0 < ‖pack (Cutoff.scale τ (h,t,W,l))‖ ∧
      ‖pack (Cutoff.scale τ (h,t,W,l))‖ ≤ M*‖(t,W)‖ := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Block) 2).exists_bound_of_continuousOn
    smooth_pack.continuous.continuousOn
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro τ hτ h t W l hp ht hl
  let T := ‖(t,W)‖
  change 0 < T at hp
  let X := Cutoff.scale τ (h,t,W,l)
  have hx : X ≠ 0 := by
    intro he
    apply (norm_pos_iff.mp hp)
    exact Prod.ext (congrArg (fun b : Block => b.2.1) he)
      (congrArg (fun b : Block => b.2.2.1) he)
  refine ⟨norm_pos_iff.mpr (cone_pack_ne hx),?_⟩
  have hu : ‖X‖ ≤ 2*T := by
    have hz : ‖τ • l‖ ≤ 2*T := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans hl
    change ‖(h,t,W,τ • l)‖ ≤ _
    simp only [Prod.norm_def,max_le_iff]
    have h₁ : ‖t‖ ≤ T := norm_fst_le (t,W)
    have h₂ : ‖W‖ ≤ T := norm_snd_le (t,W)
    change ‖h‖ ≤ T at ht
    exact ⟨by linarith,by linarith,by linarith,hz⟩
  have hv : T⁻¹ • X ∈ Metric.closedBall (0:Block) 2 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm]
    exact hu
  have hb := (hM _ hv).trans (le_max_right 1 M)
  rw [pack_scale,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp,mul_comm] at hb
  exact hb


theorem base_read (x : Base) : base false (baseRead false x).1 (baseRead false x).2 = x := by
  simp [base,baseRead,inv_smul_smul₀]

theorem rim_formula (s : Formulas) {β : Param → ℝ} (D τ : ℝ) (x : Base) (h : ℝ)
    (u : ℝ × Y) (l : Y) (n : ℝ) (hb : β (x,1) = 1) :
    n • rim s β D (x,1) (n⁻¹ • scale τ (h,u.1,u.2,l)) =
      (D/n) • Gph s.B s.r (0,0,u) := by
  have hh := Gph_smul s.B s.r n⁻¹ (0,0,u)
  simp only [Prod.smul_mk,smul_zero] at hh
  simp only [rim,Prod.smul_snd,Prod.smul_fst,scale,hb,one_mul]
  change n • D • Gph s.B s.r (0,0,n⁻¹ • u) = _
  rw [hh,smul_smul,smul_smul]
  by_cases hn : n = 0
  · simp [hn]
  congr 1
  field_simp

theorem southern {s : Formulas} {β : Param → ℝ} {D τ : ℝ} {x : Base} {h : ℝ}
    (hD : 1 ≤ D) (hb : β (x,1) = 1)
    (u : ℝ × Y) (l : Y) (hn : h < 0)
    {c M : ℝ} (hD' : 4*M ≤ D*c) (hc : c*‖u‖^2 ≤ ‖Gph s.B s.r (0,0,u)‖)
    (hm : let n := ‖pack (scale τ (h,u.1,u.2,l))‖; 0 < n ∧ n ≤ M*‖u‖) :
    4*‖u‖ ≤ ‖scaled (candidate s β D) τ (x,1) (h,u.1,u.2,l)‖ := by
  have hp := zero_lt_one.trans_le hD
  let a := scale τ (h,u.1,u.2,l)
  have hlow : a.1/‖pack a‖ ≤ 1/(2*D) :=
    (div_nonpos_of_nonpos_of_nonneg hn.le (norm_nonneg _)).trans (by positivity)
  rw [scaled,candidate,cone_low hD _ _ _ _ hlow,rim_formula _ _ _ _ _ _ _ _ hb,norm_smul,
    Real.norm_eq_abs,abs_of_pos (div_pos hp hm.1),div_mul_eq_mul_div,le_div_iff₀ hm.1]
  refine (mul_le_mul_of_nonneg_left hm.2 (by positivity : 0 ≤ 4*‖u‖)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hD' (sq_nonneg ‖u‖),
    mul_le_mul_of_nonneg_left hc hp.le]

def ClockBound (C : Collar) (M : ℝ) :=
  ∀ x ∈ C.K, ‖(baseRead false x).1‖ ≤ M ∧ ‖flip ((baseRead false x).2 - (16:ℝ) • e)‖ ≤ M

theorem clock_bound (C : Collar) : ∃ M, ClockBound C M := by
  have ht := smooth_read.continuous
  have h : Continuous (fun x => ((baseRead false x).1,
      flip ((baseRead false x).2 - (16:ℝ) • e))) :=
    ht.fst.prodMk (smooth_flip.continuous.comp (ht.snd.sub continuous_const))
  obtain ⟨M,hM⟩ := C.compact.exists_bound_of_continuousOn h.continuousOn
  refine ⟨M,fun x hx => ?_⟩
  simpa only [Prod.norm_def,max_le_iff] using hM x hx

theorem escaping_sphere {B : Sample.Polar} {E : Sample.OutputEquiv} {Δ τ ρ : ℝ}
    (hg : Geometric Δ τ ρ (Sample.inCoordinates B E)) (M : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ s : Formulas, s.B = B → s.r ∈ Icc (0:ℝ) (1/2) →
      ∀ (C : Collar) (A : Set Model), IsCompact A →
      (∀ x ∈ A, basePos false x ∈ C.K) → ClockBound C M →
      ∃ S : Shear, (∀ x ∈ A, S.g (basePos false x,1) (rawBlock false x) = finite s x) ∧
        ∀ x ∈ C.K, Lower R S x := by
  obtain ⟨c,hc,hc'⟩ := Gph_lower hg
  obtain ⟨L,hL,hL'⟩ := Gph_diff B M
  obtain ⟨N,hN,hn⟩ := cone_norm
  obtain ⟨R₀,hR₀,hr⟩ := cone_escape hc hL.le hN
  refine ⟨R₀,hR₀,?_⟩
  intro R hR s hs hr' C A ha hi hu
  obtain ⟨N',_,hn'⟩ := norm_all
  obtain ⟨d,_,hb⟩ := bound ha
  let D := max R (max (4*N'/c) d)
  have h₀ : 1 ≤ R := hR₀.trans hR
  have hD : 1 ≤ D := h₀.trans (le_max_left _ _)
  have hD' : 4*N' ≤ D*c :=
    (div_le_iff₀ hc).mp ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨S,β,t,ht,hβ,he⟩ := build s C hD
  have hti : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  refine ⟨S,?_,?_⟩
  · intro x hx
    have hb' : ‖pack (scale t (rawBlock false x))‖ ≤ D :=
      (hb x hx t hti).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [he,scaled,candidate,cone_eq hD _ _ _ _ rfl hb']
    exact front_eq s x t (hβ _ (hi _ hx))
  have hnorth : ∀ (y : ℝ) (z : Clock), base false y z ∈ C.K →
      ‖y‖ ≤ M → ‖flip (z - (16:ℝ) • e)‖ ≤ M → Expansion (onChart S y z) R := by
    intro y z hk hy hz u l hv hl
    let x : Model := ((y,z,u),l)
    have hm : onChart S y z u l = S.g (basePos false x,1) (rawBlock false x) := rfl
    rw [hm,he,interpolation s D t x (hβ _ hk)]
    obtain ⟨h₁,h₂⟩ := hn t hti u.1 u.2 l (h₀.trans hv) hl
    apply hr _ _ _ _ (hR.trans hv) h₁ h₂ (hR.trans (le_max_left _ _))
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    · unfold quadratic
      rw [hs]
      exact hc' _ hr' u
    · unfold finite quadratic
      rw [hs]
      exact hL' _ hr' y hy _ hz u
  intro x hx h u l hv hl
  rcases lt_or_ge h 0 with hn | hp
  · have hv' : ‖h‖ ≤ ‖u‖ := (le_mul_of_one_le_left (norm_nonneg h) h₀).trans hv
    have hpos := (norm_pos_iff.mpr hn.ne).trans_le hv'
    rw [he]
    exact southern hD (hβ _ hx) _ _ hn hD' (by rw [hs]; exact hc' _ hr' u)
      (hn' t hti h u.1 u.2 l hpos hv' hl)
  · obtain ⟨h₁,h₂⟩ := hu _ hx
    have hn := hnorth _ _ (by rw [base_read]; exact hx) h₁ h₂
    rw [← base_read x]
    exact northern hn (zero_lt_one.trans_le h₀) hp _ _ hv hl

#print axioms escaping_sphere
end Closing.Local.Escape

