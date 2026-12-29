module

public import ClosingVerification.BaseMap
public import ClosingVerification.FiberBox

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! The two strips and three closed escape regions in the inverse base. -/
noncomputable section
open scoped ContDiff Manifold
open Filter Topology Set Real
namespace Closing.Fold
open Local Speed

def tube (I : Set ℝ) : Set Base := {p | p 0 ∈ I ∧ |p 1| ≤ 1 ∧ |p 2| ≤ 1}
def gaps : Set ℝ := (Icc (-3) 0 ∪ Icc 3 4) ∪ Icc 16 19
def full : Set ℝ := Icc (-3) 19

theorem tube_comp {I : Set ℝ} (hi : IsCompact I) : IsCompact (tube I) := by
  have h := (hi.prod ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1:ℝ)) (b := 1)))).image pack_smooth.continuous
  convert h using 1
  ext p
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨unpack3 p,⟨a,abs_le.mp b,abs_le.mp c⟩,pack_unpack _⟩
  · rintro ⟨x,⟨a,b,c⟩,rfl⟩
    exact ⟨a,abs_le.mpr b,abs_le.mpr c⟩

theorem tube_open {I : Set ℝ} {p : Base} (h : p 0 ∈ interior I) (h₁ : |p 1| < 1) (h₂ : |p 2| < 1) :
    p ∈ interior (tube I) := by
  have hc (i : Fin 3) : Continuous (fun x : Base => x i) := by fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(hc 0).continuousAt (mem_interior_iff_mem_nhds.mp h),
    (hc 1).abs.continuousAt (gt_mem_nhds h₁),(hc 2).abs.continuousAt (gt_mem_nhds h₂)]
    with x a b c
  exact ⟨a,le_of_lt b,le_of_lt c⟩

theorem gaps_full : gaps ⊆ full := by
  rintro x ((⟨h,l⟩|⟨h,l⟩)|⟨h,l⟩) <;> exact ⟨by linarith,by linarith⟩

def box : Escape.Box where
  D := tube full
  E := tube gaps
  strip q := tube (strip q)
  Dcomp := tube_comp isCompact_Icc
  Ecomp := tube_comp ((isCompact_Icc.union isCompact_Icc).union isCompact_Icc)
  stripComp q := by cases q <;> exact tube_comp isCompact_Icc
  cover := by
    rintro p ⟨⟨⟨hl,hr⟩,hp⟩,hn⟩
    by_cases h : p 0 ≤ 0
    · exact (hn ⟨Or.inl (Or.inl ⟨hl,h⟩),hp⟩).elim
    by_cases h' : p 0 ≤ 3
    · exact Or.inl ⟨⟨by linarith,h'⟩,hp⟩
    by_cases h'' : p 0 ≤ 4
    · exact (hn ⟨Or.inl (Or.inr ⟨by linarith,h''⟩),hp⟩).elim
    by_cases h''' : p 0 ≤ 16
    · exact Or.inr ⟨⟨by linarith,h'''⟩,hp⟩
    exact (hn ⟨Or.inr ⟨by linarith,hr⟩,hp⟩).elim
  disj := by
    apply Set.disjoint_left.mpr
    rintro p ⟨⟨_,h⟩,_⟩ ⟨⟨h',_⟩,_⟩
    linarith

variable {r : Rates} {f : ℝ → ℝ} {x y : ℝ}
theorem outer (hf : Schedule r.b r.σ f) (hx : x ∈ Icc (-3:ℝ) 0 ∪ Icc 16 19)
    (hy : |y| ≤ 1/10) : out (f x) y ∈ Ioo 16 19 := by
  rcases hx with ⟨hl,hr⟩|⟨hl,hr⟩
  · have hu := hf.mono.monotone hr
    have hv := hf.mono.monotone hl
    rw [(upper (by linarith [hf.zero] : f x ≤ -3/4) hy).1]
    exact ⟨by linarith [hf.zero],by linarith [hf.left]⟩
  · have hu := hf.mono.monotone hr
    have hv := hf.mono.monotone hl
    rw [(lower (by linarith [hf.sixteen] : 3/4 ≤ f x) hy).1]
    exact ⟨by linarith [hf.sixteen],by linarith [hf.right]⟩

theorem gaps_trap (hf : Schedule r.b r.σ f) (hx : x ∈ gaps)
    (hy : |y| ≤ 1/10) : out (f x) y ∈ interior gaps := by
  have hu : Ioo 16 19 ⊆ interior gaps :=
    interior_maximal (fun _ h => Or.inr (Ioo_subset_Icc_self h)) isOpen_Ioo
  have hv : Ioo (-3) 0 ⊆ interior gaps :=
    interior_maximal (fun _ h => Or.inl (Or.inl (Ioo_subset_Icc_self h))) isOpen_Ioo
  rcases hx with (h|⟨hl,hr⟩)|h
  · exact hu (outer hf (Or.inl h) hy)
  · exact hv (turn (abs_le.mpr ⟨by linarith [hf.mono.monotone hl,hf.three],
      by linarith [hf.mono.monotone hr,hf.four]⟩) hy)
  · exact hu (outer hf (Or.inr h) hy)

theorem full_trap (hf : Schedule r.b r.σ f) (hx : x ∈ full)
    (hy : |y| ≤ 1/10) : out (f x) y ∈ interior full := by
  obtain ⟨hl,hr⟩ := hx
  rw [full,interior_Icc]
  refine ⟨by linarith [out_low (f x) hy],?_⟩
  rcases le_total x 3 with ha|ha
  · rw [(upper (by linarith [hf.mono.monotone ha,hf.three] : f x ≤ -3/4) hy).1]
    linarith [hf.mono.monotone hl,hf.left]
  rcases le_total x 4 with hb|hb
  · exact lt_trans (turn (abs_le.mpr ⟨by linarith [hf.mono.monotone ha,hf.three],
      by linarith [hf.mono.monotone hb,hf.four]⟩) hy).2 (by norm_num)
  rw [(lower (by linarith [hf.mono.monotone hb,hf.four] : 3/4 ≤ f x) hy).1]
  linarith [hf.mono.monotone hr,hf.right]

end Closing.Fold
