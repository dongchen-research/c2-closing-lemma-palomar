module

public import ClosingVerification.PassageDecay

@[expose] public section
/-! A single C² boundary solution, with both the uniform operator-norm
bounds and the exact exponential rates of the two blocks. -/
namespace Closing.Passage
open Real ContinuousLinearMap
open scoped NNReal
noncomputable section

variable {S U : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {ε a b q R : ℝ} {f : S × U → S} {g : S × U → U}
    {A : S →L[ℝ] S} {B : U ≃L[ℝ] U} {n : ℕ}
    {W : S × U → Saddle.Path n S U}

theorem solved.family (h : solved A B f g W) (hc : ContDiff ℝ 2 W) :
    Family A (B.symm : U →L[ℝ] U) f g n (sAt W) (uAt W) :=
  ⟨fun i _ => (contDiff_pi.mp hc (cut n i)).fst,
   fun i _ => (contDiff_pi.mp hc (cut n i)).snd, path_eq h⟩

def Slice (x : S) : U → S × U := fun z => (x,z)
def restricted {V : Type*} (x : S) (y : ℕ → S × U → V) := fun i => y i ∘ Slice x

theorem solved.exit_family (h : solved A B f g W) (hc : ContDiff ℝ 2 W) (x : S) :
    Family A (B.symm : U →L[ℝ] U) f g n
      (restricted x (sAt W)) (restricted x (uAt W)) := by
  have hslice : ContDiff ℝ 2 (Slice (U := U) x) := contDiff_const.prodMk contDiff_id
  refine ⟨fun i hi => ((h.family hc).cs i hi).comp hslice,
    fun i hi => ((h.family hc).cu i hi).comp hslice,?_⟩
  intro i hi
  obtain ⟨hs,hu⟩ := path_eq h i hi
  exact ⟨congrArg (fun y => y ∘ Slice x) hs,congrArg (fun y => y ∘ Slice x) hu⟩

theorem solved.exit_mixed (h : solved A B f g W) (hc : ContDiff ℝ 2 W)
    (H : Blocks A (B.symm : U →L[ℝ] U) f g a b q ε)
    (x : S) (y : U) (hr : ‖x‖ + ‖y‖ + 1 ≤ (1-(q+2*ε))*R)
    (hR : 0 ≤ R) (ht : a*ε*R ≤ 1/2) (i : ℕ) (hi : i ≤ n) :
    j1 (restricted x (sAt W) i) y ≤ exp (ε*R/b) *
      (ε * (stableFactor ε b R * unstableFactor ε a R) / b *
        b^i * (a^(n-i) * (a/(1-a)))) := by
  obtain ⟨hs,hu⟩ := endpoint_formulas h
  have hs' : restricted x (sAt W) 0 = fun _ => x := by rw [restricted,hs]; rfl
  have hu' : restricted x (uAt W) n = ⇑(ContinuousLinearMap.id ℝ U) := by rw [restricted,hu]; rfl
  have hz : j1 (restricted x (sAt W) 0) y = 0 := by rw [hs',j1,fderiv_const_apply,norm_zero]
  refine mixed_boundary H (h.exit_family hc x) y ?_ hR ht hz i hi
  rw [dataSize,hz,hs',hu',zero_add,j1_linear]
  have hid : ‖ContinuousLinearMap.id ℝ U‖ ≤ 1 := by
    apply opNorm_le_bound _ (by norm_num)
    intro z
    rw [one_mul]
    exact le_rfl
  exact (add_le_add le_rfl hid).trans hr

theorem solved.decay (h : solved A B f g W) (hc : ContDiff ℝ 2 W)
    (H : Blocks A (B.symm : U →L[ℝ] U) f g a b q ε)
    (z : S × U) (hr : ‖z.1‖ + ‖z.2‖ + 2 ≤ (1-(q+2*ε))*R)
    (ht : a*ε*R ≤ 1/2) (i : ℕ) (hi : i ≤ n) :
    ‖sAt W i z‖ + j1 (sAt W i) z ≤ stableFactor ε b R * b^i ∧
    ‖uAt W i z‖ + j1 (uAt W i) z ≤ unstableFactor ε a R * a^(n-i) := by
  refine Closing.Passage.decay H (h.family hc) z ?_ ht i hi
  obtain ⟨hs,hu⟩ := endpoint_formulas h
  rw [dataSize,hs,hu,j1_linear,j1_linear]
  have hfst : ‖fst ℝ S U‖ ≤ 1 := by
    apply opNorm_le_bound _ (by norm_num)
    intro p
    rw [one_mul]
    exact le_max_left _ _
  have hsnd : ‖snd ℝ S U‖ ≤ 1 := by
    apply opNorm_le_bound _ (by norm_num)
    intro p
    rw [one_mul]
    exact le_max_right _ _
  exact (add_le_add le_rfl (show ‖fst ℝ S U‖ + ‖snd ℝ S U‖ ≤ 2 by linarith)).trans hr

theorem uniform_passage [CompleteSpace S] [CompleteSpace U] (n : ℕ)
    (H : Blocks A (B.symm : U →L[ℝ] U) f g a b q ε) :
    ∃ W : S × U → Saddle.Path n S U, ContDiff ℝ 2 W ∧ solved A B f g W ∧
      ∀ (z : S × U) (R : ℝ), ‖z.1‖ + ‖z.2‖ + 2 ≤ (1-(q+2*ε))*R → a*ε*R ≤ 1/2 →
      (mass n (pathSize (sAt W) (uAt W) z) ≤ R) ∧
      (mass n (fun i => j2 (sAt W i) z + j2 (uAt W i) z) ≤
        2*ε*(2/(1-(q+2*ε)))^2/(1-(q+2*ε))) ∧
      ∀ i ≤ n, (‖sAt W i z‖ + j1 (sAt W i) z ≤ stableFactor ε b R * b^i ∧
        ‖uAt W i z‖ + j1 (uAt W i) z ≤ unstableFactor ε a R * a^(n-i)) := by
  let q' : ℝ≥0 := ⟨q,H.apos.le.trans H.aq⟩
  let e' : ℝ≥0 := ⟨ε,H.small⟩
  obtain ⟨W,hc,hw,hb⟩ := solution (a := q') (ε := e') (B := B) n
    (H.stable.trans H.bq) (H.unstable.trans H.aq) H.gap H.sf H.ug
  refine ⟨W,hc,hw,?_⟩
  intro z R hr ht
  obtain ⟨h0,h1,h2⟩ := hb z
  refine ⟨?_,h2,hw.decay hc H z hr ht⟩
  unfold pathSize mass
  rw [Finset.sum_add_distrib]
  refine (add_le_add h0 h1).trans ?_
  change (‖z.1‖ + ‖z.2‖)/(1-(q+2*ε)) + 2/(1-(q+2*ε)) ≤ R
  rw [← add_div,div_le_iff₀ (sub_pos.mpr H.gap),mul_comm R]
  exact hr

#print axioms solved.exit_mixed
#print axioms uniform_passage
end
end Closing.Passage

