module

public import ClosingVerification.C2Chart

@[expose] public section
/-! The product stereographic atlas on the product of spheres.
Each of its charts is the product of Mathlib's standard charts. -/
noncomputable section
open Metric Set Module Function
open scoped ContDiff InnerProductSpace RealInnerProductSpace
namespace Closing.Charts
open Global
set_option maxHeartbeats 1500000

local instance dim (n : ℕ) : Fact (finrank ℝ (E (n+1)) = n+1) := ⟨by simp [E]⟩

theorem smooth_fwd {n : ℕ} (p x : ↥(Sphere n))
    (h : x ∈ (stereographic' n p).source) :
    ContDiffAt ℝ ∞ (fun y => stereographic' n p (Global.unit n y)) x.val := by
  rw [stereographic'_source] at h
  have hne : x ≠ p := h
  have hi : innerSL ℝ p.val x.val ≠ 1 :=
    fun he => hne ((sphere_ext_iff p x).mpr he).symm
  have hs : ContDiffAt ℝ ∞ (stereoToFun p.val) x.val :=
    contDiffOn_stereoToFun.contDiffAt
      ((isOpen_ne_fun (innerSL ℝ p.val).continuous continuous_const).mem_nhds hi)
  have h' : ContDiffAt ℝ ∞ (stereoToFun p.val) (Global.unit n x.val).val := by
    rw [unit_val]
    exact hs
  let L := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    n (ne_zero_of_mem_unit_sphere p)).repr
  exact L.contDiff.contDiffAt.comp _
    (h'.comp (f := fun a => (Global.unit n a).val) x.val (Local.unit_smooth n x))

theorem smooth_bwd {n : ℕ} (p : ↥(Sphere n)) :
    ContDiff ℝ ∞ (fun y => ((stereographic' n p).symm y).val) := by
  let L := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    n (ne_zero_of_mem_unit_sphere p)).repr
  exact (contDiff_stereoInvFunAux.comp (ℝ ∙ p.val)ᗮ.subtypeL.contDiff).comp L.symm.contDiff

def stereo (p : M) : Chart where
  toOpenPartialHomeomorph := (stereographic' 3 p.1).prod (stereographic' 25 p.2)
  fwd x h :=
    ((smooth_fwd p.1 x.1 h.1).comp (embed x) contDiffAt_fst).prodMk
      ((smooth_fwd p.2 x.2 h.2).comp (embed x) contDiffAt_snd)
  bwd z _ :=
    ((smooth_bwd p.1).contDiffAt.comp z contDiffAt_fst).prodMk
      ((smooth_bwd p.2).contDiffAt.comp z contDiffAt_snd)

theorem stereo_source (p : M) : (stereo p).source = {p.1}ᶜ ×ˢ {p.2}ᶜ := by
  simp [stereo]

theorem stereo_target (p : M) : (stereo p).target = Set.univ := by
  simp [stereo]

theorem stereo_cover (x : M) : ∃ p : M, x ∈ (stereo p).source := by
  refine ⟨(-x.1,-x.2),?_⟩
  rw [stereo_source]
  exact ⟨ne_neg_of_mem_unit_sphere ℝ x.1,ne_neg_of_mem_unit_sphere ℝ x.2⟩

/-- The chart centered at x projects from the antipodes. -/
theorem stereo_chartAt (x : M) :
    chartAt (ModelProd (E 3) (E 25)) x = (stereo (-x.1,-x.2)).toOpenPartialHomeomorph := rfl

/-- The charts in the standard product atlas are exactly the charts
obtained by independently choosing the 2 poles. -/
theorem stereo_atlas :
    atlas (ModelProd (E 3) (E 25)) M =
      Set.range (fun p : M => (stereo p).toOpenPartialHomeomorph) := by
  ext c
  constructor
  · rintro ⟨c₁,⟨p₁,rfl⟩,c₂,⟨p₂,rfl⟩,rfl⟩
    exact ⟨(p₁,p₂),rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,⟨p.1,rfl⟩,_,⟨p.2,rfl⟩,rfl⟩

#print axioms stereo_cover
#print axioms stereo_atlas
end Closing.Charts
