module

public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
/-! Uniform persistence of a compact family of regular zeros under
perturbations that still vanish on the prescribed set. -/
open Filter Topology
open scoped ContDiff
noncomputable section
namespace Starting.Persistence

variable {P Z U Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [CompleteSpace P] [CompleteSpace Z] [CompleteSpace U]

def vertical (F : P × Z × U → Y) (x : P × Z × U) : U →L[ℝ] Y :=
  fderiv ℝ F x ∘L (ContinuousLinearMap.inr ℝ P (Z × U) ∘L ContinuousLinearMap.inr ℝ Z U)

set_option maxHeartbeats 800000 in
/-- The center of the normal chart is allowed to move in all U coordinates.
Using the chart twice avoids a choice of a global normal frame. -/
theorem local_persistence (F : P × Z × U → Y) (hF : ContDiff ℝ 1 F)
    (p : P) (y : Z × U) (hy : F (p,y) = 0) (hs : Function.Surjective (vertical F (p,y))) :
    ∀ᶠ x in 𝓝 (p,y), Function.Surjective (vertical F x) ∧
      ((∀ w, F (p,x.2.1,w) = 0 → F (x.1,x.2.1,w) = 0) →
        F x = 0 → F (p,x.2) = 0) := by
  have hinv' : (vertical F (p,y)).HasRightInverse :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hs
  obtain ⟨r,hr⟩ := hinv'
  let B := (ContinuousLinearMap.inr ℝ P (Z × U) ∘L ContinuousLinearMap.inr ℝ Z U) ∘L r
  let M (x : P × Z × U) := fderiv ℝ F x ∘L B
  have hm : Continuous M := (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have he : M (p,y) = ContinuousLinearMap.id ℝ Y := ContinuousLinearMap.ext hr
  have hi : (M (p,y)).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ Y, he.symm⟩
  have hs' : ∀ᶠ x in 𝓝 (p,y), Function.Surjective (vertical F x) := by
    filter_upwards [(hm.tendsto _).eventually hi.eventually_nhds] with x hx
    obtain ⟨e,he⟩ := hx
    intro b
    obtain ⟨u,hu⟩ := e.surjective b
    exact ⟨r u, (congrArg (fun m : Y →L[ℝ] Y => m u) he).symm.trans hu⟩
  let H (v : (P × Z × U) × Y) := F (v.1 + B v.2)
  have hH : ContDiffAt ℝ 1 H ((p,y),0) :=
    (hF.comp (contDiff_fst.add (B.contDiff.comp contDiff_snd))).contDiffAt
  have h0 : H ((p,y),0) = 0 := by simp [H,hy]
  have hinv : (fderiv ℝ H ((p,y),0) ∘L ContinuousLinearMap.inr ℝ (P × Z × U) Y).IsInvertible := by
    have h₁ := (hH.differentiableAt one_ne_zero).hasFDerivAt.comp (0:Y)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (p,y) (0:Y))
    have hB : HasFDerivAt (fun v : Y => (p,y) + B v) B 0 :=
      B.hasFDerivAt.const_add (p,y)
    have h₂ := ((hF.differentiable one_ne_zero) ((p,y) + B 0)).hasFDerivAt.comp (0:Y) hB
    rw [h₁.unique h₂, map_zero, add_zero]
    exact hi
  let g := hH.implicitFunction one_ne_zero hinv
  have hg : g (p,y) = 0 := hH.implicitFunction_apply_self one_ne_zero hinv
  have hg' : ContinuousAt g (p,y) := (hH.contDiffAt_implicitFunction one_ne_zero hinv).continuousAt
  have hsol : ∀ᶠ x in 𝓝 (p,y), H (x,g x) = 0 := by
    rw [← h0]
    exact hH.eventually_apply_implicitFunction one_ne_zero hinv
  have huniq : ∀ᶠ v in 𝓝 ((p,y),(0:Y)), H v = 0 ↔ g v.1 = v.2 := by
    simpa only [h0] using hH.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv
  let base (x : P × Z × U) := (p,x.2)
  have hb : Tendsto base (𝓝 (p,y)) (𝓝 (p,y)) :=
    (continuous_const.prodMk continuous_snd).tendsto _
  have ht : Tendsto (fun x => g (base x)) (𝓝 (p,y)) (𝓝 0) := by
    rw [← hg]
    exact hg'.tendsto.comp hb
  filter_upwards [hs', hb.eventually hsol, (tendsto_id.prodMk_nhds ht).eventually huniq,
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually huniq] with x hsx hx hn hz
  refine ⟨hsx, ?_⟩
  intro hp hz'
  have hzero : g x = 0 := hz.mp (by simpa [H] using hz')
  have hshift (a : P × Z × U) (w : Y) :
      H (a,w) = F (a.1,a.2.1,a.2.2 + r w) := by
    change F (a + ((0:P),(0:Z),r w)) = _
    congr 1
    ext <;> simp
  have hh : g x = g (base x) := hn.mp (by
    rw [hshift]
    rw [hshift] at hx
    exact hp _ hx)
  rw [← hh,hzero] at hx
  simpa [H,base] using hx

/-- A common bound on the possible zeros allows one to work on a compact
set K, even if the clock parameter ranges over a proper closed subset. -/
theorem uniform (F : P × Z × U → Y) (hF : ContDiff ℝ 1 F) (p : P)
    {K : Set (Z × U)} (hK : IsCompact K)
    (hr : ∀ y ∈ K, F (p,y) = 0 → Function.Surjective (vertical F (p,y)))
    (hp : ∀ q, ∀ y ∈ K, ∀ w, F (p,y.1,w) = 0 → F (q,y.1,w) = 0) :
    ∀ᶠ q in 𝓝 p, ∀ y ∈ K, (F (q,y) = 0 ↔ F (p,y) = 0) ∧
      (F (q,y) = 0 → Function.Surjective (vertical F (q,y))) := by
  have ht : ∀ᶠ q in 𝓝 p, ∀ y ∈ K, y ∈ K → F (q,y) = 0 →
      F (p,y) = 0 ∧ Function.Surjective (vertical F (q,y)) := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    by_cases he : F (p,y) = 0
    · filter_upwards [local_persistence F hF p y he (hr y hy he)] with x hx hxy hfx
      exact ⟨hx.2 (hp x.1 x.2 hxy) hfx, hx.1⟩
    · filter_upwards [hF.continuous.continuousAt.eventually_ne he] with x hx _ hfx
      exact (hx hfx).elim
  filter_upwards [ht] with q h y hy
  exact ⟨⟨fun hq => (h y hy hy hq).1, hp q y hy y.2⟩,fun hq => (h y hy hy hq).2⟩

#print axioms uniform
end Starting.Persistence
