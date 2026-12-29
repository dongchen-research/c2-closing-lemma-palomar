module

public import ClosingVerification.METOrbit
public import ClosingVerification.METBasis
public import ClosingVerification.METEuclidean

@[expose] public section
/-!
The two-sided finite-dimensional multiplicative ergodic theorem in the
form needed here. A continuous cocycle takes a closed family of subspaces
of constant finite rank to itself and is injective on each fibre. Over
an ergodic probability the list of exponents is independent of the point.
The proof uses triangular reduction on the frame bundle, as in Oseledets'
original approach. No Lyapunov regularity is assumed.
-/
noncomputable section
open Filter Topology Function MeasureTheory
namespace Closing.MET
set_option maxHeartbeats 2200000
variable {d : ℕ} {X U V : Type} [MetricSpace X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The norm is positive at all times. Its logarithmic rate is the largest
exponent with nonzero coefficient in the chosen basis. -/
def Rate (l c : Fin d → ℝ) (w : ℕ → ℝ) : Prop :=
  (∀ n, 0 < w n) ∧ ∃ i, c i ≠ 0 ∧ (∀ j, c j ≠ 0 → l j ≤ l i) ∧
    Tendsto (fun n : ℕ => Real.log (w n) / n) atTop (𝓝 (l i))

/-- B is a basis at time 0, propagated in both directions by the original
cocycle. Both limits apply simultaneously to every nonzero combination. -/
def RegularOrbit (f : X ≃ₜ X) (T : X → Submodule ℝ U) (A : X → U →L[ℝ] U)
    (x : X) (l : Fin d → ℝ) : Prop :=
  ∃ (p : ℤ → X) (B : ℤ → Fin d → U) (b : Module.Basis (Fin d) ℝ (T x)),
    p 0 = x ∧ (∀ n, p (n+1) = f (p n)) ∧
    (∀ j, B 0 j = (b j : U)) ∧ (∀ n j, B n j ∈ T (p n)) ∧
    (∀ n j, A (p n) (B n j) = B (n+1) j) ∧
    ∀ c : Fin d → ℝ, (∃ i, c i ≠ 0) →
      Rate l c (fun n : ℕ => ‖∑ j, c j • B (n:ℤ) j‖) ∧
      Rate (fun i => -l i) c (fun n : ℕ => ‖∑ j, c j • B (-(n:ℤ)) j‖)

private theorem rate_in_frame (L : U ≃L[ℝ] V) {E : ℤ → Fin d → V}
    {Q : ℤ → Fin d → Fin d → ℝ} {l : Fin d → ℝ}
    (he : ∀ n, Orthonormal ℝ (E n)) (hq : Tri Q l)
    (c : Fin d → ℝ) (hc : ∃ i, c i ≠ 0) :
    Rate l c (fun n : ℕ => ‖∑ j, c j • L.symm (frameVec E Q n j)‖) := by
  let v (n : ℤ) := ∑ j, c j • L.symm (frameVec E Q n j)
  have hv (n : ℤ) : L (v n) = ∑ i, row Q c i n • E n i := by
    simp only [v,map_sum,map_smul,L.apply_symm_apply,frameVec,row,Finset.smul_sum,
      smul_smul,Finset.sum_smul]
    rw [Finset.sum_comm]
  obtain ⟨C,hC,h1,h2⟩ := norm_compare L
  refine max_rate (w := fun n => ‖v n‖) hq hc hC (fun n i => ?_) (fun n => ?_)
  · have hi := abs_real_inner_le_norm (E n i) (L (v n))
    rw [(he n).norm_eq_one,one_mul] at hi
    refine le_trans ?_ (hi.trans (h1 _))
    rw [hv,(he n).inner_right_fintype (fun k => row Q c k n) i]
  · apply (h2 _).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [hv]
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun i _ => by rw [norm_smul,Real.norm_eq_abs,(he n).norm_eq_one,mul_one]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ U] [NeZero d]

theorem oseledets (f : X ≃ₜ X) (T : X → Submodule ℝ U) (A : X → U →L[ℝ] U)
    (hc : Continuous A) (hclosed : IsClosed {p : X × U | p.2 ∈ T p.1})
    (hd : ∀ x, Module.finrank ℝ (T x) = d) (hinj : ∀ x, Set.InjOn (A x) (T x))
    (hmap : ∀ x, ∀ v ∈ T x, A x v ∈ T (f x))
    (μ : ProbabilityMeasure X) (hμ : Ergodic (f : X → X) (μ : Measure X)) :
    ∃ l : Fin d → ℝ, ∀ᵐ x ∂(μ : Measure X), RegularOrbit f T A x l := by
  let L := toEuclidean (E := U)
  obtain ⟨hc',ht',hd',hi',hm'⟩ := transport L f T A hc hclosed hd hinj hmap
  obtain ⟨l,hl⟩ := orbit_frames f _ _ hc' ht' hd' hi' hm' μ hμ
  refine ⟨l,?_⟩
  filter_upwards [hl] with x hx
  obtain ⟨p,E,Q,h0,hp,hE,ht,hQ,hs⟩ := hx
  subst x
  let D := L.toLinearEquiv.toLinearMap.comp (T (p 0)).subtype
  have hm (v : T (p 0)) : D v ∈ pushT L T (p 0) := by
    change L.symm (L (v : U)) ∈ T (p 0)
    rw [L.symm_apply_apply]
    exact v.property
  have hi : Injective D := fun v w h => Subtype.ext (L.injective h)
  obtain ⟨b,hb⟩ := pull_basis (pushT L T (p 0)) (E 0) (Q 0) D
    (hE 0) (ht 0) (hQ.upper 0) (hQ.pos 0) (hd _) (hd' _) hi hm
  refine ⟨p,(fun n j => L.symm (frameVec E Q n j)),b,rfl,hp,?_,?_,?_,?_⟩
  · intro j
    exact (L.symm_apply_eq.mpr (hb j).symm)
  · intro n j
    have hm' : frameVec E Q n j ∈ pushT L T (p n) :=
      (pushT L T (p n)).sum_mem fun i _ => (pushT L T (p n)).smul_mem _ (ht n i)
    exact hm'
  · intro n j
    apply L.injective
    rw [L.apply_symm_apply]
    exact hs n j
  · intro c hc
    exact ⟨rate_in_frame L hE hQ c hc,
      rate_in_frame L (E := fun n => E (-n)) (fun n => hE (-n)) hQ.reverse c hc⟩

#print axioms oseledets
end Closing.MET
