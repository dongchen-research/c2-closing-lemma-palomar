module

public import ClosingVerification.FiberEstimate

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Uniform compact switch box chosen before the tolerance. The strict
scalar tests follow on the whole box by continuity at r = 0. -/
noncomputable section
namespace Closing.Local.Escape
open Angular Global Filtration Set Filter Topology

theorem inEuclid_cont : Continuous inEuclid := continuous_fst.prodMk
  ((cont_z.comp continuous_snd.fst).prodMk
    ((EuclideanSpace.equiv (Fin 13) ℝ).symm.continuous.comp continuous_snd.snd))

theorem physical_bound (b : Box) (R : ℝ) :
    ∃ D : Set Physical, IsCompact D ∧ ∀ x y, Bounded b R false x → Bounded b R true y →
      (x.1.1,y.1.2.1,x.1.2.2) ∈ D := by
  have h₁ := (b.stripComp false).image (cont_read false).fst
  have h₂ := (b.stripComp true).image (cont_read true).snd
  refine ⟨_,h₁.prod (h₂.prod (isCompact_closedBall 0 R)),?_⟩
  intro x y hx hy
  refine ⟨⟨_,hx.1,?_⟩,⟨_,hy.1,?_⟩,?_⟩
  · simp only [basePos,base_inverse]
  · simp only [basePos,base_inverse]
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_fst_le (x.1.2.2,x.2)).trans hx.2

theorem tin_local (p : V) : tin (inEuclid p) = p.1 - X₀ p := rfl
theorem vout_local (p : V) : vout (inEuclid p) = Y₀ p := rfl

private theorem uniform {L : Set V} (hL : IsCompact L) (f : ℝ × V → ℝ)
    (hf : Continuous f) (h : ∀ p, 0 < f (0,p)) : ∀ᶠ r : ℝ in 𝓝 0, ∀ p ∈ L, 0 < f (r,p) := by
  have hi : {(0:ℝ)} ×ˢ L ⊆ {a | 0 < f a} := by
    rintro ⟨r,p⟩ ⟨hr,_⟩
    change r = 0 at hr
    subst r
    exact h p
  obtain ⟨u,v,hu,_,hu',hv,h⟩ := generalized_tube_lemma isCompact_singleton hL
    (isOpen_lt continuous_const hf) hi
  filter_upwards [hu.mem_nhds (hu' (mem_singleton 0))] with r hr
  intro p hp
  exact h (show (r,p) ∈ u ×ˢ v from ⟨hr,hv hp⟩)

private theorem scalar_test {L : Set V} (hL : IsCompact L) {f g : V → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ p ∈ L, |f p - (1-r)*(f p+r*g p)| < 1/64 := by
  let k (a : ℝ × V) := 1/64 - |f a.2 - (1-a.1)*(f a.2+a.1*g a.2)|
  have hh : Continuous k := by unfold k; fun_prop
  have hp : ∀ p, 0 < k (0,p) := by intro p; norm_num [k]
  filter_upwards [uniform hL k hh hp] with r hr
  exact fun p hp => sub_pos.mp (hr p hp)

theorem reading_slack {L : Set V} (hL : IsCompact L) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ p ∈ L,
      tin (inEuclid p) < (physical r p).2.2.1 + 1/64 ∧
      vout (inEuclid p) < (physical r p).2.2.2 0 + 1/64 := by
  have hx : Continuous X₀ := by unfold X₀; fun_prop
  have hy : Continuous Y₀ := by unfold Y₀; fun_prop
  have hu : Continuous X₁ := by unfold X₁ Quadrics.M₁; fun_prop
  have hv : Continuous Y₁ := by unfold Y₁ Quadrics.M₂; fun_prop
  filter_upwards [scalar_test hL hx hu,scalar_test hL hy hv] with r hr hs
  intro p hp
  rw [tin_local,vout_local]
  simp only [physical,cons_head]
  constructor
  · linarith only [(abs_lt.mp (hr p hp)).1]
  · linarith only [(abs_lt.mp (hs p hp)).2]

theorem switch_box (b : Box) (R : ℝ) : ∃ K : Set Concrete.V, IsCompact K ∧
    ∀ᶠ r : ℝ in 𝓝 0, r ∈ Icc (0:ℝ) (1/2) → SwitchBox b R r K := by
  obtain ⟨D,hD,hd⟩ := physical_bound b R
  obtain ⟨L,hL,hl⟩ := inverse_box hD
  obtain ⟨m,hm⟩ := hL.exists_bound_of_continuousOn inEuclid_cont.continuousOn
  refine ⟨_,isCompact_closedBall 0 (m+1),?_⟩
  filter_upwards [reading_slack hL] with r hr
  intro hr' x y hx hy
  let z : Physical := (x.1.1,y.1.2.1,x.1.2.2)
  have hz : inverse r z ∈ L := hl r hr' z (hd _ _ hx hy)
  have ht := hr _ hz
  rw [physical_inverse hr'.2 z] at ht
  refine ⟨Metric.ball_subset_interior_closedBall ?_,ht⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact (hm _ hz).trans_lt (lt_add_one _)

#print axioms switch_box
end Closing.Local.Escape

