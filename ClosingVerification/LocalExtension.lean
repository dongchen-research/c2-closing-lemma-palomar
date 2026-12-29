module

public import ClosingVerification.LocalSphere

@[expose] public section
/-! Extension across the missing base point. A compactly supported smooth
equivalence on ℝ³ × S²⁵ and its inverse give a smooth diffeomorphism in
the extrinsic model on S³ × S²⁵. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology
namespace Closing.Local
open Global

abbrev Core := E 3 × ↥(Sphere 25)
abbrev CoreA := E 3 × E 26

def coreEmbed (x : Core) : CoreA := (x.1,x.2.val)
def coreRadial (F : Core → Core) (p : CoreA) := coreEmbed (F (p.1,Global.unit 25 p.2))
def CoreRegular (F : Core → Core) := ∀ x, ContDiffAt ℝ ∞ (coreRadial F) (coreEmbed x)
def Supported (F : Core → Core) := ∃ K : Set Core, IsCompact K ∧ ∀ x ∉ K, F x = x

def intoM (x : Core) : M := (fromPlane x.1,x.2)
def intoCore (x : M) : Core := (proj x.1,x.2)
def toCoreA (x : A) : CoreA := (proj (Global.unit 3 x.1),x.2)
def toA (x : CoreA) : A := ((fromPlane x.1).val,x.2)

theorem intoM_cont : Continuous intoM :=
  (fromPlane_cont.comp continuous_fst).prodMk continuous_snd

@[simp] theorem intoCore_M (x : Core) : intoCore (intoM x) = x := by
  simp [intoM,intoCore,proj_fromPlane]
theorem intoM_core (x : M) (h : x.1 ≠ pole) : intoM (intoCore x) = x := by
  simp [intoM,intoCore,fromPlane_proj x.1 h]

def extend (F : Core → Core) (x : M) : M := by
  classical
  exact if x.1 = pole then x else intoM (F (intoCore x))

theorem extend_into (F : Core → Core) (x : Core) :
    extend F (intoM x) = intoM (F x) := by
  have hn : (intoM x).1 ≠ pole := fromPlane_ne x.1
  simp [extend,hn]

theorem extend_inverse {F G : Core → Core} (h : Function.LeftInverse G F) :
    Function.LeftInverse (extend G) (extend F) := by
  intro x
  by_cases hx : x.1 = pole
  · simp [extend,hx]
  have he : extend F x = intoM (F (intoCore x)) := by simp [extend,hx]
  rw [he,extend_into,h _,intoM_core x hx]

theorem near_pole {F : Core → Core} (hs : Supported F) {x : M} (hx : x.1 = pole) :
    extend F =ᶠ[𝓝 x] id := by
  obtain ⟨K,hk,ho⟩ := hs
  have hn : x ∈ (intoM '' K)ᶜ := by
    rintro ⟨y,_,rfl⟩
    exact fromPlane_ne _ hx
  filter_upwards [(hk.image intoM_cont).isClosed.isOpen_compl.mem_nhds hn] with y hy
  by_cases h : y.1 = pole
  · simp [extend,h]
  have hv : intoCore y ∉ K := fun h' => hy ⟨intoCore y,h',intoM_core y h⟩
  simp [extend,h,ho _ hv,intoM_core y h]

theorem regular_off_pole {F : Core → Core} (hf : CoreRegular F)
    {x : M} (hx : x.1 ≠ pole) :
    ContDiffAt ℝ ∞ (radial (extend F)) (embed x) := by
  have ht : ContDiffAt ℝ ∞ toCoreA (embed x) :=
    ((proj_smooth x.1 hx).comp (embed x) contDiffAt_fst).prodMk contDiffAt_snd
  have hu : ContDiff ℝ ∞ toA :=
    (fromPlane_smooth.comp contDiff_fst).prodMk contDiff_snd
  have hd : ContDiffAt ℝ ∞ (coreRadial F) (toCoreA (embed x)) := by
    simp only [toCoreA,embed,unit_val]
    exact hf (intoCore x)
  have hr := hu.contDiffAt.comp (embed x) (hd.comp (embed x) ht)
  refine hr.congr_of_eventuallyEq ?_
  have he : ∀ᶠ z in 𝓝 x, z.1 ≠ pole :=
    (isOpen_ne_fun continuous_fst continuous_const).mem_nhds hx
  have hc : Tendsto retract (𝓝 (embed x)) (𝓝 x) := by
    simpa only [retract_embed] using (retract_cont x).tendsto
  filter_upwards [hc.eventually he] with z hz
  change embed (extend F (retract z)) = _
  rw [extend, ite_eq_right hz]
  rfl

theorem regular_extension {F : Core → Core} (hf : CoreRegular F) (hs : Supported F) :
    Regular ∞ (extend F) := by
  intro x
  by_cases hx : x.1 = pole
  · have hc : Tendsto retract (𝓝 (embed x)) (𝓝 x) := by
      simpa only [retract_embed] using (retract_cont x).tendsto
    refine (retract_smooth x).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (near_pole hs hx)] with z hz
    exact congrArg embed hz
  exact regular_off_pole hf hx

theorem support_inverse (F : Core ≃ Core) (hs : Supported F) : Supported F.symm := by
  obtain ⟨K,hk,h⟩ := hs
  refine ⟨K,hk,fun x hx => F.injective ?_⟩
  rw [F.apply_symm_apply,h x hx]

theorem compactify (F : Core ≃ Core) (hf : CoreRegular F) (hi : CoreRegular F.symm)
    (hs : Supported F) : ∃ g : Global.Diff, Smooth g ∧
      (∀ x, g (intoM x) = intoM (F x)) ∧
      (∀ x : M, x.1 = pole → (g : M → M) =ᶠ[𝓝 x] id) := by
  have h := regular_extension hf hs
  have h' := regular_extension hi (support_inverse F hs)
  let e : M ≃ₜ M :=
    ⟨⟨extend F,extend F.symm,extend_inverse F.left_inv,extend_inverse F.right_inv⟩,
      regular_cont h,regular_cont h'⟩
  have both : (2 : WithTop ℕ∞) ≤ ∞ := by norm_num
  let g : Global.Diff := ⟨e,fun x => (h x).of_le both,fun x => (h' x).of_le both⟩
  exact ⟨g,⟨h,h'⟩,extend_into F,fun _ hx => near_pole hs hx⟩

#print axioms compactify
end Closing.Local

