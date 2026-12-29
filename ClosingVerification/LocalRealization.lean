module

public import ClosingVerification.LocalGluing
public import ClosingVerification.LocalMaps

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The smooth skew product and extension to the two spheres. H denotes
the inverse base map as in the manuscript. This part assumes a compactly
supported H and the four fiber isotopies on disjoint base collars. -/
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace Closing.Local
open Global

def skew (H : Base ≃ₘ[ℝ] Base) (F : Field) : Core ≃ Core where
  toFun z := (H.symm z.1,F z.1 z.2)
  invFun z := (H z.1,(F (H z.1)).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

theorem skew_smooth (H : Base ≃ₘ[ℝ] Base) {F : Field}
    (h : FiberSmooth (fun x => F x)) : CoreRegular (skew H F) := by
  rintro ⟨x,y⟩
  exact (H.symm.contDiff.comp (contDiff_fst (F := E 26))).contDiffAt.prodMk (h x y)

theorem skew_back (H : Base ≃ₘ[ℝ] Base) {F : Field}
    (h : FiberSmooth (fun x => (F x).symm)) : CoreRegular (skew H F).symm := by
  rintro ⟨x,y⟩
  let j : CoreA → CoreA := fun z => (H z.1,z.2)
  have hc : ContDiff ℝ ∞ j := (H.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have h₁ : ContDiff ℝ ∞ (fun z : CoreA => H z.1) := H.contDiff.comp contDiff_fst
  exact h₁.contDiffAt.prodMk ((h (H x) y).comp (f := j) (x,y.val) hc.contDiffAt)

def BaseSupport (H : Base ≃ₘ[ℝ] Base) :=
  ∃ K : Set Base, IsCompact K ∧ ∀ x ∉ K, H x = x

theorem skew_supported {H : Base ≃ₘ[ℝ] Base} {F : Field} (hh : BaseSupport H)
    (hf : ∃ K : Set Base, IsCompact K ∧ ∀ x ∉ K, F x = Equiv.refl _) :
    Supported (skew H F) := by
  obtain ⟨u,hu,hh⟩ := hh
  obtain ⟨v,hv,hf⟩ := hf
  refine ⟨(u ∪ v) ×ˢ univ,(hu.union hv).prod isCompact_univ,?_⟩
  rintro ⟨x,y⟩ hx
  have ha := hh x (fun h => hx ⟨Or.inl h,mem_univ _⟩)
  have hb := hf x (fun h => hx ⟨Or.inr h,mem_univ _⟩)
  have hc : H.symm x = x := by rw [← ha, H.symm_apply_apply,ha]
  change (H.symm x,F x y) = (x,y)
  rw [hc,hb]
  rfl

/-- Smooth realization on S³ × S²⁵, agreeing on whole collars of the
four compact transition sets. -/
theorem realize (H : Base ≃ₘ[ℝ] Base) (hh : BaseSupport H)
    (p : Fin 4 → Patch) (hp : disjointRegions p) :
    ∃ g : Global.Diff, Smooth g ∧
      (∀ x : M, x.1 = pole → (g : M → M) =ᶠ[𝓝 x] id) ∧
      ∀ i, ∀ x ∈ (p i).K, ∀ᶠ a in 𝓝 x, ∀ y : Fiber,
        g (intoM (a,y)) = intoM (H.symm a,(p i).φ a 1 y) := by
  obtain ⟨F,hf,hi,hs,he⟩ := glue p hp
  obtain ⟨g,hg,ha,hb⟩ := compactify (skew H F) (skew_smooth H hf) (skew_back H hi)
    (skew_supported hh hs)
  refine ⟨g,hg,hb,?_⟩
  intro i x hx
  filter_upwards [he i x hx] with z hz
  intro y
  rw [ha]
  change intoM (H.symm z,F z y) = _
  rw [hz]

#print axioms skew_back
#print axioms realize
end Closing.Local

