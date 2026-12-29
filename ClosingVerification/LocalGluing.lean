module

public import ClosingVerification.LocalExtension
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section
/-! Smooth localization of the four specified fiber isotopies. The
cutoffs are constructed from compactness, and give exactly the target
equivalence on a neighborhood of each prescribed compact set. -/
noncomputable section
open Function Set Filter Topology
open scoped ContDiff
namespace Closing.Local
open Global

abbrev Base := E 3
abbrev Fiber := ↥(Sphere 25)

def radialFamily (F : Base → ℝ → Fiber → Fiber) (q : Base × ℝ × E 26) :=
  (F q.1 q.2.1 (Global.unit 25 q.2.2)).val

def FamilySmooth (U : Set Base) (F : Base → ℝ → Fiber → Fiber) :=
  ∀ x ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∀ y : Fiber,
    ContDiffAt ℝ ∞ (radialFamily F) (x,t,y.val)

/-- The family is required to be smooth only on the local base collar,
including both endpoints of the parameter interval. -/
structure Patch where
  U : Set Base
  K : Set Base
  opened : IsOpen U
  compact : IsCompact K
  inside : K ⊆ U
  φ : Base → ℝ → Fiber ≃ Fiber
  start : ∀ x ∈ U, φ x 0 = Equiv.refl _
  fw : FamilySmooth U (fun x t => φ x t)
  bw : FamilySmooth U (fun x t => (φ x t).symm)

structure Cut (p : Patch) where
  f : Base → ℝ
  smooth : ContDiff ℝ ∞ f
  bound : ∀ x, f x ∈ Icc (0:ℝ) 1
  cover : ∀ x ∈ p.K, ∀ᶠ y in 𝓝 x, f y = 1
  comp : IsCompact (closure (support f))
  sub : closure (support f) ⊆ p.U

theorem cut_exists (p : Patch) : Nonempty (Cut p) := by
  obtain ⟨s,hs,hk,ht,hc⟩ :=
    exists_open_between_and_isCompact_closure p.compact p.opened p.inside
  obtain ⟨u,hu,hl,hr,hc'⟩ :=
    exists_open_between_and_isCompact_closure hc p.opened ht
  obtain ⟨f,hf,hb,hφ,h₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hu
    isClosed_closure hl
  refine ⟨⟨f,hf,fun x => hb ⟨x,rfl⟩,?_,by rwa [hφ],by rwa [hφ]⟩⟩
  intro x hx
  filter_upwards [hs.mem_nhds (hk hx)] with y hy
  exact (h₁ y).mp (subset_closure hy)

abbrev Field := Base → Fiber ≃ Fiber
def fiberRadial (F : Base → Fiber → Fiber) (q : CoreA) :=
  (F q.1 (Global.unit 25 q.2)).val

def FiberSmooth (F : Base → Fiber → Fiber) :=
  ∀ x : Base, ∀ y : Fiber, ContDiffAt ℝ ∞ (fiberRadial F) (x,y.val)

theorem family_at {p : Patch} (c : Cut p) {F : Base → ℝ → Fiber → Fiber}
    (h : FamilySmooth p.U F) {x : Base} (hx : x ∈ p.U) (y : Fiber) :
    ContDiffAt ℝ ∞ (fiberRadial (fun a => F a (c.f a))) (x,y.val) := by
  let j : CoreA → Base × ℝ × E 26 := fun z => (z.1,c.f z.1,z.2)
  have hj : ContDiff ℝ ∞ j :=
    contDiff_fst.prodMk ((c.smooth.comp contDiff_fst).prodMk contDiff_snd)
  exact (h x hx (c.f x) (c.bound x) y).comp (f := j) (x,y.val) hj.contDiffAt

variable (p : Fin 4 → Patch) (c : ∀ i, Cut (p i))

def disjointRegions := ∀ i j, i ≠ j → Disjoint (p i).U (p j).U

def patchField (x : Base) : Fiber ≃ Fiber := by
  classical
  exact if h : ∃ i, x ∈ (p i).U then
    (p h.choose).φ x ((c h.choose).f x) else Equiv.refl _

theorem patch_at (h : disjointRegions p) (i : Fin 4) {x : Base} (hx : x ∈ (p i).U) :
    patchField p c x = (p i).φ x ((c i).f x) := by
  have hi : ∃ j, x ∈ (p j).U := ⟨i,hx⟩
  rw [patchField,dite_eq_left hi]
  have he : hi.choose = i := by
    by_contra hn
    exact Set.disjoint_left.mp (h _ _ hn) hi.choose_spec hx
  rw [he]

def carrier := ⋃ i, closure (support (c i).f)
theorem carrier_compact : IsCompact (carrier p c) := isCompact_iUnion fun i => (c i).comp

theorem patch_outside (h : disjointRegions p) {x : Base} (hx : x ∉ carrier p c) :
    patchField p c x = Equiv.refl _ := by
  by_cases hu : ∃ i, x ∈ (p i).U
  · obtain ⟨i,hi⟩ := hu
    have hf : (c i).f x = 0 :=
      notMem_support.mp (fun ho => hx (mem_iUnion.mpr ⟨i,subset_closure ho⟩))
    rw [patch_at p c h i hi,hf,(p i).start x hi]
  rw [patchField,dite_eq_right hu]

/-- Simultaneously treats the forward and inverse families. -/
theorem patched_smooth (h : disjointRegions p)
    (A : (Fiber ≃ Fiber) → Fiber → Fiber)
    (ha : ∀ y, A (Equiv.refl _) y = y)
    (hf : ∀ i, FamilySmooth (p i).U (fun x t => A ((p i).φ x t))) :
    FiberSmooth (fun x => A (patchField p c x)) := by
  intro x y
  by_cases hx : x ∈ carrier p c
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hu := (c i).sub hi
    refine (family_at (c i) (hf i) hu y).congr_of_eventuallyEq ?_
    filter_upwards [((p i).opened.preimage continuous_fst).mem_nhds
      (show (x,y.val) ∈ Prod.fst ⁻¹' (p i).U from hu)] with z hz
    simp only [fiberRadial,patch_at p c h i hz]
  · have hd : ContDiffAt ℝ ∞ (fun z : CoreA => (Global.unit 25 z.2).val) (x,y.val) :=
      (unit_smooth 25 y).comp (f := Prod.snd) (x,y.val) contDiffAt_snd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [((carrier_compact p c).isClosed.isOpen_compl.preimage continuous_fst).mem_nhds
      (show (x,y.val) ∈ Prod.fst ⁻¹' (carrier p c)ᶜ from hx)] with z hz
    simp only [fiberRadial,patch_outside p c h hz,ha]

theorem glue (h : disjointRegions p) :
    ∃ F : Field, FiberSmooth (fun x => F x) ∧ FiberSmooth (fun x => (F x).symm) ∧
      (∃ K : Set Base, IsCompact K ∧ ∀ x ∉ K, F x = Equiv.refl _) ∧
      ∀ i, ∀ x ∈ (p i).K, ∀ᶠ a in 𝓝 x, F a = (p i).φ a 1 := by
  let e : ∀ i, Cut (p i) := fun i => Classical.choice (cut_exists (p i))
  refine ⟨patchField p e,patched_smooth p e h (fun φ => φ) (fun _ => rfl) (fun i => (p i).fw),
    patched_smooth p e h (fun φ => φ.symm) (fun _ => rfl) (fun i => (p i).bw),
    ⟨carrier p e,carrier_compact p e,fun _ => patch_outside p e h⟩,?_⟩
  intro i x hx
  filter_upwards [(e i).cover x hx,(p i).opened.mem_nhds ((p i).inside hx)] with a ha hb
  rw [patch_at p e h i hb,ha]

#print axioms glue
end Closing.Local

