module

public import ClosingVerification.CompactError

@[expose] public section
/-! The moving fixed point and centered perturbation of a linear saddle. -/
noncomputable section
namespace Closing.Saddle
open Filter Topology Center
open scoped NNReal
set_option maxHeartbeats 1100000

variable {P E : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : P} {R : P → E → E} {T : E →L[ℝ] E}

theorem fixed_center [CompleteSpace E] (h : RegularAt p R) (h₀ : R p = 0)
    (H : E ≃L[ℝ] E) (hi : ∀ x, H x = x - T x) :
    ∃ c : P → E, c p = 0 ∧ ContinuousAt c p ∧
      ∀ᶠ q in 𝓝 p, T (c q) + R q (c q) = c q := by
  let F := fun q x => x - H.symm (R q x)
  have hh : RegularAt p F := (RegularAt.const contDiff_id).sub (h.post H.symm.contDiff)
  have hnom : F p =ᶠ[𝓝 0] id := by
    filter_upwards with x
    simp [F,h₀]
  obtain ⟨g,hg,he,hn⟩ := Joint.inverse (hh 0) hnom
  have ht : Tendsto (fun q : P => (q,(0:E))) (𝓝 p) (𝓝 (p,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨fun q => g q 0,hn.self_of_nhds,hg.value.tendsto.comp ht,?_⟩
  filter_upwards [ht.eventually he] with q hq
  have hx : g q 0 = H.symm (R q (g q 0)) := sub_eq_zero.mp hq.1
  have hy : g q 0 - T (g q 0) = R q (g q 0) := by
    rw [← hi]
    exact H.eq_symm_apply.mp hx
  rw [← hy]; abel

theorem Errors.translate {g : E → E} {ε : ℝ≥0} (h : Errors g ε) (c : E) :
    ErrorBound (fun x => g (x+c) - g c) ε := by
  let u : E → E := fun x => x+c
  have hu : ContDiff ℝ 2 u := contDiff_id.add contDiff_const
  have hf : ∀ x, HasFDerivAt u (ContinuousLinearMap.id ℝ E) x :=
    fun x => (hasFDerivAt_id x).add_const _
  have hd (x : E) : DifferentiableAt ℝ g x := h.smooth.differentiable (by decide) x
  have he : fderiv ℝ (fun x => g (x+c) - g c) = fun x => fderiv ℝ g (x+c) := by
    funext x
    exact (((hd (u x)).hasFDerivAt.comp x (hf x)).sub_const (g c)).fderiv
  refine ⟨(h.smooth.comp hu).sub contDiff_const,by simp,?_,?_⟩
  · intro x
    rw [he]
    exact h.first _
  · intro x
    rw [he]
    have he' : fderiv ℝ (fun z => fderiv ℝ g (z+c)) x =
        fderiv ℝ (fderiv ℝ g) (x+c) :=
      ((Center.second_diff (h.smooth.contDiffAt (x := u x))).hasFDerivAt.comp x (hf x)).fderiv
    rw [he']
    exact h.second _

theorem centered [CompleteSpace E] (h : RegularAt p R) (h₀ : R p = 0)
    {ε : P → ℝ≥0} (he : Tendsto (fun q => (ε q : ℝ)) (𝓝 p) (𝓝 0)) (he₀ : ε p = 0)
    (hu : ∀ᶠ q in 𝓝 p, Errors (R q) (ε q))
    (H : E ≃L[ℝ] E) (hi : ∀ x, H x = x - T x) :
    ∃ c : P → E, c p = 0 ∧ ContinuousAt c p ∧
      (∀ᶠ q in 𝓝 p, T (c q) + R q (c q) = c q) ∧
      Deviates p (fun q x => T (x + c q) + R q (x + c q) - c q) T := by
  obtain ⟨c,hc,ht,hf⟩ := fixed_center h h₀ H hi
  refine ⟨c,hc,ht,hf,ε,he,he₀,?_⟩
  filter_upwards [hf,hu] with q hq hr
  have hd : (fun x => T (x+c q) + R q (x+c q) - c q - T x) =
      (fun x => R q (x+c q) - R q (c q)) := by
    funext x
    rw [map_add,show R q (c q) = c q - T (c q) by exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hq)]
    abel
  rw [hd]
  exact hr.translate _

#print axioms fixed_center
#print axioms Errors.translate
#print axioms centered
end Closing.Saddle
