module

public import ClosingVerification.LocalGrowth

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

noncomputable section
namespace Closing.Local
open Angular Set Metric

abbrev IntervalR := ↥(Icc (0:ℝ) (1/2))
abbrev Last := ℝ × Y

theorem inverse_cont {X : Type*} [TopologicalSpace X]
    {r : X → IntervalR} {p : X → Physical} (hr : Continuous r) (hp : Continuous p) :
    Continuous (fun x => inverse (r x).val (p x)) := by
  let t : X → ↥(Iic (1/2:ℝ)) := fun x => ⟨(r x).val,(r x).property.2⟩
  have ht : Continuous t := (continuous_subtypeVal.comp hr).subtype_mk _
  exact inverse_joint.comp (ht.prodMk hp)

theorem Gph_cont (B : Sample.Polar) {X : Type*} [TopologicalSpace X]
    {r : X → IntervalR} {p : X → Physical} (hr : Continuous r) (hp : Continuous p) :
    Continuous (fun x => Gph B (r x).val (p x)) := by
  let L : V →L[ℝ] V →L[ℝ] Y :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)
  have h := inverse_cont hr hp
  exact (continuous_const (y := (2:ℝ)⁻¹)).smul ((L.continuous.comp h).clm_apply h)

theorem Gph_nozero {B : Sample.Polar} {e : Sample.OutputEquiv} {Δ τ ρ : ℝ}
    (hg : Geometric Δ τ ρ (Sample.inCoordinates B e))
    {r : ℝ} (hr : r ≤ 1/2) {U : Last} (hu : U ≠ 0) :
    Gph B r (0,0,U) ≠ 0 := by
  intro h
  obtain ⟨C,_,hc⟩ := hg.bounds
  let w := (inverse r (0,0,U)).2.2
  have hz : Sample.inCoordinates B e (0,WithLp.toLp 2 (0:Clock),WithLp.toLp 2 w) = 0 :=
    (congrArg e h).trans (map_zero _)
  have hb : ‖(WithLp.toLp 2 w : Concrete.U)‖ ≤ C * |(0:ℝ)| := (hc _ hz).1.1
  rw [abs_zero,mul_zero] at hb
  have hw : w = 0 := congrArg (fun x : Concrete.U => x.ofLp)
    (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
  have he : inverse r (0,0,U) = 0 := Prod.ext rfl (Prod.ext rfl hw)
  have h0 : inverse r 0 = 0 := by simpa using inv_scale r 0 0
  apply hu
  exact congrArg (fun p : Physical => p.2.2) ((physical_inverse hr).injective (he.trans h0.symm))

private theorem unit_lower_aux (F : IntervalR × Last → Y) (hf : Continuous F)
    (hp : ∀ z : IntervalR × Last, z.2 ≠ 0 → F z ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : IntervalR, ∀ u : Last, ‖u‖ = 1 → c ≤ ‖F (r,u)‖ := by
  let A : Set (IntervalR × Last) := univ ×ˢ sphere 0 1
  have ha : IsCompact A := isCompact_univ.prod (isCompact_sphere _ _)
  have hn : A.Nonempty :=
    ⟨(⟨0,by norm_num⟩,1,0),mem_univ _,by simp [Prod.norm_def]⟩
  obtain ⟨z,hz,hm⟩ := ha.exists_isMinOn hn hf.norm.continuousOn
  have hnz : z.2 ≠ 0 := by
    intro h
    have := hz.2
    simp [h] at this
  refine ⟨‖F z‖,norm_pos_iff.mpr (hp z hnz),fun r u hu => ?_⟩
  exact hm (show (r,u) ∈ A from ⟨mem_univ _,by simpa using hu⟩)

theorem Gph_unit_lower {B : Sample.Polar} {e : Sample.OutputEquiv} {Δ τ ρ : ℝ}
    (hg : Geometric Δ τ ρ (Sample.inCoordinates B e)) :
    ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc (0:ℝ) (1/2), ∀ U : Last,
      ‖U‖ = 1 → c ≤ ‖Gph B r (0,0,U)‖ := by
  let F := fun z : IntervalR × Last => Gph B z.1.val (0,0,z.2)
  have hf : Continuous F := Gph_cont B (p := fun z : IntervalR × Last => (0,0,z.2))
    continuous_fst (continuous_const.prodMk (continuous_const.prodMk continuous_snd))
  obtain ⟨c,hc,hm⟩ := unit_lower_aux F hf (fun z => Gph_nozero hg z.1.property.2)
  exact ⟨c,hc,fun r hr => hm ⟨r,hr⟩⟩

theorem Gph_lower {B : Sample.Polar} {e : Sample.OutputEquiv} {Δ τ ρ : ℝ}
    (hg : Geometric Δ τ ρ (Sample.inCoordinates B e)) :
    ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc (0:ℝ) (1/2), ∀ U : Last,
      c * ‖U‖^2 ≤ ‖Gph B r (0,0,U)‖ := by
  obtain ⟨c,hc,hm⟩ := Gph_unit_lower hg
  refine ⟨c,hc,fun r hr U => ?_⟩
  by_cases hu : U = 0
  · simp [hu]
  let u := ‖U‖⁻¹ • U
  have hpos := norm_pos_iff.mpr hu
  have hunit : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']
  have hle := hm r hr u hunit
  have he : ‖U‖ • ((0,0,u) : Physical) = (0,0,U) := by
    change (‖U‖ • (0:ℝ),‖U‖ • (0:Clock),‖U‖ • u) = _
    have ht : ‖U‖ • u = U := smul_inv_smul₀ hpos.ne' U
    rw [smul_zero,smul_zero,ht]
  have hscale := Gph_smul B r ‖U‖ (0,0,u)
  rw [he] at hscale
  rw [hscale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

#print axioms Gph_lower
private theorem Gph_affine (B : Sample.Polar) (r t : ℝ) (p q : Physical) :
    Gph B r (p + t • q) - Gph B r (t • q) =
      Gph B r p + t • (Gph B r (p+q) - Gph B r q - Gph B r p) := by
  simp only [Gph,inv_sum,inv_scale,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_add,smul_sub,smul_comm t ((2:ℝ)⁻¹)]
  abel

set_option maxHeartbeats 1000000 in
theorem Gph_diff (B : Sample.Polar) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Icc (0:ℝ) (1/2), ∀ y : ℝ, ‖y‖ ≤ M →
      ∀ z : Clock, ‖z‖ ≤ M → ∀ U : Last,
      ‖Gph B r (y,z,U) - Gph B r (0,0,U)‖ ≤ C * (1 + ‖U‖) := by
  let A : Set (IntervalR × Physical × Physical) :=
    univ ×ˢ closedBall 0 M ×ˢ closedBall 0 1
  have ha : IsCompact A :=
    isCompact_univ.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let F := fun z : IntervalR × Physical × Physical => Gph B z.1.val z.2.1
  let H := fun z : IntervalR × Physical × Physical =>
    Gph B z.1.val (z.2.1 + z.2.2) - Gph B z.1.val z.2.2 - F z
  have hf : Continuous F := Gph_cont B continuous_fst continuous_snd.fst
  have hh : Continuous H :=
    ((Gph_cont B continuous_fst (continuous_snd.fst.add continuous_snd.snd)).sub
      (Gph_cont B continuous_fst continuous_snd.snd)).sub hf
  obtain ⟨C,hc⟩ := ha.exists_bound_of_continuousOn (hf.prodMk hh).continuousOn
  refine ⟨|C| + 1,by positivity,fun r hr y hy z hz U => ?_⟩
  let p : Physical := (y,z,0)
  let u := ‖U‖⁻¹ • U
  let q : Physical := (0,0,u)
  have he : ‖U‖ • u = U := by
    by_cases hu : U = 0
    · simp [u,hu]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) U
  have hunit : ‖u‖ ≤ 1 := by
    by_cases hu : U = 0
    · simp [u,hu]
    have hp := norm_pos_iff.mpr hu
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have ha' : ((⟨r,hr⟩ : IntervalR),p,q) ∈ A := by
    refine ⟨mem_univ _,?_,?_⟩
    · rw [mem_closedBall,dist_zero_right]
      exact max_le hy (max_le hz (by simpa using (norm_nonneg y).trans hy : ‖(0:Last)‖ ≤ M))
    · rw [mem_closedBall,dist_zero_right]
      exact max_le (by simp : ‖(0:ℝ)‖ ≤ 1) (max_le (by simp : ‖(0:Clock)‖ ≤ 1) hunit)
  have hb := (hc _ ha').trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  rw [Prod.norm_def,max_le_iff] at hb
  let w := ((⟨r,hr⟩ : IntervalR),p,q)
  have hb' : ‖F w + ‖U‖ • H w‖ ≤ (|C| + 1) * (1 + ‖U‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact (add_le_add hb.1 (mul_le_mul_of_nonneg_left hb.2 (norm_nonneg _))).trans_eq (by ring)
  have eq : ‖U‖ • q = (0,0,U) := by
    change (‖U‖ • (0:ℝ),‖U‖ • (0:Clock),‖U‖ • u) = _
    rw [he,smul_zero,smul_zero]
  have eq' : p + ‖U‖ • q = (y,z,U) := by simp [p,eq]
  have hd := Gph_affine B r ‖U‖ p q
  rw [eq',eq] at hd
  rw [hd]
  exact hb'

#print axioms Gph_diff
end Closing.Local


