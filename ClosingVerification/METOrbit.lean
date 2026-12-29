module

public import ClosingVerification.METFrame
public import ClosingVerification.METErg
public import ClosingVerification.METColumns
public import ClosingVerification.METDiagonal
public import ClosingVerification.METVector

@[expose] public section
/-! A regular triangular frame over almost every point. The vector of
rates is chosen before the point, using a single ergodic lift. -/
noncomputable section
open Filter Topology Function MeasureTheory
namespace Closing.MET
set_option maxHeartbeats 2000000
variable {X V : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ}

private theorem compact_bound {Y : Type} [MetricSpace Y] [CompactSpace Y] {u : Y → ℝ}
    (hu : Continuous u) : ∃ C, ∀ y, |u y| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  exact ⟨C,fun y => by simpa only [Real.norm_eq_abs] using hC y (Set.mem_univ y)⟩

def frameVec (E : ℤ → Fin d → V) (Q : ℤ → Fin d → Fin d → ℝ)
    (n : ℤ) (j : Fin d) : V := ∑ i, Q n i j • E n i

/-- The columns in the moving frame already solve the unmodified cocycle
equations, including in negative time. -/
theorem orbit_frames (f : X ≃ₜ X) (T : X → Submodule ℝ V) (A : X → V →L[ℝ] V)
    (hc : Continuous A) (hclosed : IsClosed {p : X × V | p.2 ∈ T p.1})
    (hd : ∀ x, Module.finrank ℝ (T x) = d) (hinj : ∀ x, Set.InjOn (A x) (T x))
    (hmap : ∀ x, ∀ v ∈ T x, A x v ∈ T (f x))
    (μ : ProbabilityMeasure X) (hμ : Ergodic (f : X → X) (μ : Measure X)) :
    ∃ l : Fin d → ℝ, ∀ᵐ x ∂(μ : Measure X),
      ∃ (p : ℤ → X) (E : ℤ → Fin d → V) (Q : ℤ → Fin d → Fin d → ℝ),
        p 0 = x ∧ (∀ n, p (n+1) = f (p n)) ∧
        (∀ n, Orthonormal ℝ (E n)) ∧ (∀ n i, E n i ∈ T (p n)) ∧ Tri Q l ∧
        ∀ n j, A (p n) (frameVec E Q n j) = frameVec E Q (n+1) j := by
  obtain ⟨Y,mY,cY,g,π,E,R,hπ,hs,he,hE,ht,hR,hpos,htr,hex⟩ :=
    frame_extension f T A hc hclosed hd hinj hmap
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hr (i j : Fin d) : Continuous (fun y => R y i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hR)
  let u (i : Fin d) (y : Y) := Real.log (R y i i)
  have hu (i : Fin d) : Continuous (u i) := (hr i i).log (fun z => (hpos z i).ne')
  obtain ⟨l,hl⟩ := ergodic_lift f g π hπ hs he μ hμ u hu
  refine ⟨l,?_⟩
  filter_upwards [hl] with x hx
  obtain ⟨y,hy,havg⟩ := hx
  let z (n : ℤ) := (g ^ n) y
  have hz (n : ℤ) : z (n+1) = g (z n) := by
    unfold z
    rw [add_comm n 1,zpow_add,zpow_one,Homeomorph.mul_apply]
  have hb (i j : Fin d) : ∃ C, ∀ n : ℤ, |R (z n) i j| ≤ C := by
    obtain ⟨C,hC⟩ := compact_bound (hr i j)
    exact ⟨C, fun n => hC (z n)⟩
  choose D hD using fun i => diagonal g y (fun y => R y i i) (fun y => hpos y i)
    (l i) (havg i).1 (havg i).2 (compact_bound (hu i))
  obtain ⟨Q,hq,hdiag,hbq,hsq⟩ := columns (fun n => R (z n)) l D (fun n => htr (z n)) hb hD
  refine ⟨π ∘ z,E ∘ z,Q,?_,?_,fun n => hE _,fun n => ht _,⟨hq,?_,hbq,?_⟩,?_⟩
  · simpa only [comp_apply,z,zpow_zero,Homeomorph.one_apply] using hy
  · intro n
    simp only [comp_apply,hz,he.eq]
  · intro n i
    rw [hdiag]
    exact (hD i).1 n
  · intro i
    simp only [hdiag]
    exact (hD i).2.2.2
  · intro n j
    simp only [frameVec,comp_apply,map_sum,map_smul,hex,hsq,Finset.smul_sum,
      Finset.sum_smul,smul_smul,hz]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

#print axioms orbit_frames
end Closing.MET
