module

public import ClosingVerification.LocalShear
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! A compactness estimate for the nonlinear part of the shear. On
the compact product of the parameter support with the unit sphere the
joint map is Lipschitz. Positive homogeneity gives a global bound through
the cone vertex, where no differentiability is required. -/
noncomputable section
open scoped ContDiff NNReal
open Set Filter Topology Metric
namespace Closing.Local
open Global Angular

private theorem unit_rep (f : Block → Y)
    (deg : ∀ c : ℝ, 0 < c → ∀ x, f (c • x) = c • f x) (x : Block) :
    ∃ u : Block, ‖u‖ = 1 ∧ x = ‖x‖ • u ∧ f x = ‖x‖ • f u := by
  by_cases hx : x = 0
  · subst x
    have ht := deg 2 (by norm_num) 0
    rw [smul_zero,two_smul] at ht
    have h0 : f 0 = 0 := add_left_cancel (show f 0 + f 0 = f 0 + 0 from
      ht.symm.trans (add_zero _).symm)
    exact ⟨(1,0,0,0),by simp [Prod.norm_def],by simp,by simp [h0]⟩
  · have hp := norm_pos_iff.mpr hx
    let u : Block := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      unfold u
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
        inv_mul_cancel₀ hp.ne']
    have he : x = ‖x‖ • u := (smul_inv_smul₀ hp.ne' x).symm
    exact ⟨u,hu,he,(congrArg f he).trans (deg _ hp u)⟩

/-- Quantitative homogeneous extension from the sphere in the max norm. -/
theorem homogeneous_lip (f : Block → Y)
    (deg : ∀ c : ℝ, 0 < c → ∀ x, f (c • x) = c • f x)
    {C L : ℝ} (hl : 0 ≤ L)
    (b : ∀ x, ‖x‖ = 1 → ‖f x‖ ≤ C)
    (l : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖f x - f y‖ ≤ L * ‖x - y‖)
    (x y : Block) : ‖f x - f y‖ ≤ (2 * L + C) * ‖x - y‖ := by
  obtain ⟨u,hu,hx,hfx⟩ := unit_rep f deg x
  obtain ⟨v,hv,hy,hfy⟩ := unit_rep f deg y
  have hv' : ‖y - ‖x‖ • v‖ ≤ ‖x - y‖ := by
    calc
      _ = ‖‖y‖ • v - ‖x‖ • v‖ := by conv_lhs => rw [hy]
      _ = |‖x‖ - ‖y‖| := by rw [← sub_smul,norm_smul,Real.norm_eq_abs,hv,mul_one,abs_sub_comm]
      _ ≤ _ := abs_norm_sub_norm_le _ _
  have hu' : ‖x‖ * ‖u - v‖ ≤ 2 * ‖x - y‖ := by
    calc
      _ = ‖‖x‖ • u - ‖x‖ • v‖ := by rw [← smul_sub,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
      _ = ‖x - ‖x‖ • v‖ := by rw [← hx]
      _ ≤ _ := (norm_sub_le_norm_sub_add_norm_sub _ y _).trans
        ((add_le_add le_rfl hv').trans_eq (two_mul _).symm)
  have h₁ : ‖‖x‖ • f u - ‖x‖ • f v‖ ≤ L * (2 * ‖x - y‖) := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (l u v hu hv) (norm_nonneg x)).trans
      ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left hu' hl))
  have h₂ : ‖‖x‖ • f v - ‖y‖ • f v‖ ≤ ‖x - y‖ * C := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (abs_norm_sub_norm_le x y) (b v hv) (norm_nonneg _) (norm_nonneg _)
  rw [hfx,hfy]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (‖x‖ • f v) _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

theorem cone_lip_all (g : Param → Block → Y)
    (degree : ∀ p (c : ℝ), 0 < c → ∀ z, g p (c • z) = c • g p z)
    (hs : ∀ p x, x ≠ 0 → ContDiffAt ℝ ∞ (fun a : Param × Block => g a.1 a.2) (p,x))
    (hk : ∃ K : Set Param, IsCompact K ∧ ∀ p ∉ K, ∀ x, g p x = 0) :
    ∃ L : ℝ≥0, ∀ p, LipschitzWith L (g p) := by
  obtain ⟨K,hK,hzero⟩ := hk
  let A := K ×ˢ sphere (0 : Block) 1
  let F := fun a : Param × Block => g a.1 a.2
  have ha : IsCompact A := hK.prod (isCompact_sphere _ _)
  have sm (z : Param × Block) (hz : z ∈ A) : ContDiffAt ℝ 1 F z := by
    have hm : ‖z.2‖ = 1 := by simpa [mem_sphere] using hz.2
    exact (hs z.1 z.2 (fun h => by simp [h] at hm)).of_le (by simp)
  have loc : LocallyLipschitzOn A F := by
    intro z hz
    obtain ⟨L,T,ht,hl⟩ := (sm z hz).exists_lipschitzOnWith
    exact ⟨L,T,mem_nhdsWithin_of_mem_nhds ht,hl⟩
  obtain ⟨L,hl⟩ := loc.exists_lipschitzOnWith_of_compact ha
  obtain ⟨C,hc⟩ := ha.exists_bound_of_continuousOn (f := F)
    (fun z hz => (sm z hz).continuousAt.continuousWithinAt)
  refine ⟨⟨2 * L + |C|,by positivity⟩,fun p => lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  by_cases hp : p ∈ K
  · have hmem (u : Block) (hu : ‖u‖ = 1) : (p,u) ∈ A :=
      ⟨hp,by simpa [mem_sphere] using hu⟩
    have hb (u : Block) (hu : ‖u‖ = 1) : ‖g p u‖ ≤ |C| :=
      (hc _ (hmem _ hu)).trans (le_abs_self _)
    have hdist (u v : Block) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
        ‖g p u - g p v‖ ≤ L * ‖u - v‖ := by
      have ht := hl.norm_sub_le (hmem _ hu) (hmem _ hv)
      simpa [F,Prod.norm_def] using ht
    rw [dist_eq_norm,dist_eq_norm]
    exact homogeneous_lip _ (degree p) L.coe_nonneg hb hdist x y
  · rw [hzero p hp,hzero p hp,dist_self]
    exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg

theorem cone_lip (g : Param → Block → Y)
    (degree : ∀ p (c : ℝ), 0 < c → ∀ z, g p (c • z) = c • g p z)
    (hs : ∀ p x, x ≠ 0 → ContDiffAt ℝ ∞ (fun a : Param × Block => g a.1 a.2) (p,x))
    (hk : ∃ K : Set Param, IsCompact K ∧ ∀ p ∉ K, ∀ x, g p x = 0) :
    ∃ L : ℝ≥0, ∀ p h t W, LipschitzWith L (fun u => g p (h,t,W,u)) := by
  obtain ⟨L,hL⟩ := cone_lip_all g degree hs hk
  refine ⟨L,fun p h t W => lipschitzWith_iff_dist_le_mul.mpr fun u v => ?_⟩
  simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using
    (hL p).dist_le_mul (h,t,W,u) (h,t,W,v)

#print axioms cone_lip
end Closing.Local
