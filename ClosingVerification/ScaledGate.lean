module

public import ClosingVerification.RegularError
public import ClosingVerification.FilterPositive

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Uniform bounds in the scaled switch. Coercivity precedes any
assumption of boundedness on the thirteen remaining coordinates. -/
noncomputable section
open Filter Topology Set
namespace Closing.Gate
open Concrete Homogeneous Geometry Oval Filtration
variable {Δ τ ρ : ℝ} {G : V → Out}

def energy (G : V → Out) (p : V) : ℝ := ‖G p‖ + p.1^2 + ‖p.2.1‖^2

theorem coercive (hg : Geometric Δ τ ρ G) (hc : Continuous G) :
    ∃ c > (0:ℝ), ∀ p : V, c * ‖p‖^2 ≤ energy G p := by
  have he : Continuous (energy G) := by unfold energy; fun_prop
  obtain ⟨y,hy,hmin⟩ := (isCompact_sphere (0:V) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) he.continuousOn
  have hpos : 0 < energy G y := by
    by_contra! h
    unfold energy at h
    have hz : G y = 0 := norm_eq_zero.mp (le_antisymm
      (by nlinarith [sq_nonneg y.1,sq_nonneg ‖y.2.1‖]) (norm_nonneg _))
    have hn : y ≠ 0 := norm_ne_zero_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp hy]; norm_num)
    obtain ⟨C,_,hb⟩ := hg.bounds
    have h₁ := (hb y hz).2 hn
    have h₂ := lt_of_le_of_lt (abs_nonneg _) h₁.2
    nlinarith [norm_nonneg (G y),sq_nonneg ‖y.2.1‖]
  refine ⟨energy G y,hpos,?_⟩
  intro p
  by_cases hp : p = 0
  · subst p; simp [energy]
  have hn := norm_pos_iff.mpr hp
  have hm : ‖‖p‖⁻¹ • p‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hn.ne']
  have hs (a : ℝ) (x : V) : energy G (a • x) = a^2 * energy G x := by
    simp only [energy,hg.homogeneous,norm_smul,Real.norm_eq_abs,abs_sq,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,sq_abs,mul_add]
  calc
    _ ≤ energy G (‖p‖⁻¹ • p) * ‖p‖^2 :=
      mul_le_mul_of_nonneg_right (hmin (mem_sphere_zero_iff_norm.mpr hm)) (sq_nonneg _)
    _ = energy G p := by
      rw [mul_comm,← hs,smul_inv_smul₀ hn.ne']

/-- The bounded affine part costs M(1+‖p‖), while the second-order
remainder can be absorbed uniformly. -/
theorem absorb (hg : Geometric Δ τ ρ G) (hc : Continuous G)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ η R : ℝ, 0 < η ∧ 1 ≤ R ∧ ∀ p : V,
      |p.1| ≤ 2 → ‖p.2.1‖ ≤ 2 →
      ‖G p‖ ≤ M*(1+‖p‖) + η*‖p‖^2 → ‖p‖ ≤ R := by
  obtain ⟨c,hc',hb⟩ := coercive hg hc
  refine ⟨c/2,max 1 ((4*M+16)/c),by positivity,le_max_left _ _,?_⟩
  intro p h₁ h₂ h
  by_contra! h'
  obtain ⟨ha,hb'⟩ := max_lt_iff.mp h'
  have hd := (div_lt_iff₀ hc').mp hb'
  have hm := mul_lt_mul_of_pos_right hd (lt_trans zero_lt_one ha)
  have h₃ := sq_le_sq' (abs_le.mp h₁).1 (abs_le.mp h₁).2
  have h₄ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  have h₅ := hb p
  unfold energy at h₅
  nlinarith only [hm,h₃,h₄,h₅,h,ha,mul_le_mul_of_nonneg_left ha.le hM]

/-- Reject unequal lengths when the larger clock is near one,
with no information on the phase of the smaller clock. -/
theorem equal_lengths {K : Set V} {δ : ℝ} (ht : Tolerance G K δ)
    {p : V} (hk : p ∈ K) (hr : ‖G p‖ ≤ δ)
    {n m : ℕ} (hy : Filtration.Gate δ n p.1) (hz : Filtration.Gate δ m ‖p.2.1‖)
    (h : n = 0 ∨ m = 0) : n = 0 ∧ m = 0 := by
  rcases classify ht.2.1 hy hz (ht.2.2 p hk hr) with h' | h'
  · omega
  exact ⟨h'.1,h'.2.1⟩

/-- Both clock replacement and vertical correction cost at most C times
the common residual bound. The supplied exact direction is unchanged. -/
theorem close_to_oval (hg : Geometric Δ τ ρ G) (hs : ContDiff ℝ 1 G)
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : V) (z : Z) (η : ℝ), ‖p‖ ≤ R → ‖z‖ = 1 →
      |p.1-1| ≤ η → ‖p.2.1-z‖ ≤ η → ‖G p‖ ≤ η → C*η < 1 →
      ∃ i : Label, ∃ y ∈ component τ i, ‖p - (1,z,param τ ρ z i y)‖ ≤ C*η := by
  obtain ⟨L,hl⟩ := hs.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:V) R) (isCompact_closedBall _ _)
  obtain ⟨c,hc,h⟩ := RegularError.oval_bound hg hs R
  have hc' : 1 ≤ c * (L+1:ℝ) := one_le_mul_of_one_le_of_one_le hc (by simp)
  refine ⟨c * (L+1:ℝ),hc',?_⟩
  intro p z η hp hz ha hb hr he
  have hη : 0 ≤ η := (norm_nonneg _).trans hr
  have hu : ‖p.2.2‖ ≤ R := (norm_snd_le _).trans ((norm_snd_le _).trans hp)
  let q : V := (1,z,p.2.2)
  have hq : ‖q‖ ≤ R := by
    simp only [q,Prod.norm_def,norm_one,hz,max_le_iff]
    exact ⟨hR,hR,hu⟩
  have hd : ‖p-q‖ ≤ η := by
    simp only [q,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,sub_self,
      norm_zero,max_le_iff]
    exact ⟨ha,hb,hη⟩
  have hgq : ‖G q‖ ≤ (L+1:ℝ)*η := by
    have ht := hl.dist_le_mul p (by simpa [Metric.mem_closedBall] using hp) q
      (by simpa [Metric.mem_closedBall] using hq)
    rw [dist_eq_norm,dist_eq_norm] at ht
    have ht' := ht.trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
    have ht'' := norm_sub_le (G p) (G p - G q)
    rw [sub_sub_cancel] at ht''
    linarith
  have hb' : c*‖G q‖ ≤ c*(L+1:ℝ)*η := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hgq (by linarith)
  obtain ⟨i,y,hy,hw⟩ := h z hz p.2.2 hu (hb'.trans_lt he)
  refine ⟨i,y,hy,?_⟩
  have hf : η ≤ c*(L+1:ℝ)*η := le_mul_of_one_le_left hη hc'
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff]
  exact ⟨ha.trans hf,hb.trans hf,hw.trans hb'⟩

#print axioms coercive
#print axioms absorb
#print axioms equal_lengths
#print axioms close_to_oval
end Closing.Gate

