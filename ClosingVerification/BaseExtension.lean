module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Function Set Filter Topology
open scoped ContDiff Manifold NNReal
namespace Closing.BaseExtension
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Inversion for a small compact deformation is by a contraction, while
the inverse function theorem supplies smoothness of the inverse. -/
theorem small (g : E → E) (hg : ContDiff ℝ ∞ g)
    (hd : ∀ x, ‖fderiv ℝ g x‖ ≤ 1/2) :
    ∃ d : E ≃ₘ[ℝ] E, ∀ x, d x = x + g x := by
  let f (x : E) := x + g x
  have hf : ContDiff ℝ ∞ f := contDiff_id.add hg
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hl : LipschitzWith (1/2 : ℝ≥0) g :=
    lipschitzWith_of_nnNorm_fderiv_le (hg.differentiable (by simp)) (fun x => by exact_mod_cast hd x)
  have hc (y : E) : ContractingWith (1/2 : ℝ≥0) (fun x => y - g x) :=
    ⟨by norm_num,lipschitzWith_iff_norm_sub_le.mpr (by
      intro x z
      rw [sub_sub_sub_cancel_left,norm_sub_rev]
      exact hl.norm_sub_le x z)⟩
  have hb : Bijective f := by
    constructor
    · intro x y h
      exact (hc (f y)).fixedPoint_unique'
        (by change f y - g x = x; rw [← h]; simp [f])
        (by change f y - g y = y; simp [f])
    · intro y
      let a := ContractingWith.fixedPoint _ (hc y)
      have ha : y - g a = a := (hc y).fixedPoint_isFixedPt
      exact ⟨a,(sub_eq_iff_eq_add.mp ha).symm⟩
  let e := Equiv.ofBijective f hb
  have hfi : ContDiff ℝ ∞ e.symm := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    let x := e.symm y
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    let D := ContinuousLinearMap.id ℝ E + fderiv ℝ g x
    have hD : HasFDerivAt f D x :=
      (hasFDerivAt_id _).add ((hg.differentiable hn) x).hasFDerivAt
    have hi : Injective D := by
      intro a b he
      let v := a-b
      have hv : D v = 0 := by simp [v, he]
      change v + fderiv ℝ g x v = 0 at hv
      have hv' : fderiv ℝ g x v = -v := eq_neg_of_add_eq_zero_right hv
      by_contra hn'
      have hlt : ‖fderiv ℝ g x‖ < 1 := lt_of_le_of_lt (hd x) (by norm_num)
      have ha := (fderiv ℝ g x).le_opNorm v
      rw [hv',norm_neg] at ha
      exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hn')) hlt).not_ge ha
    have hs : Surjective D.toLinearMap := LinearMap.injective_iff_surjective.mp hi
    let L := (LinearEquiv.ofBijective D.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
    have hL : HasFDerivAt f (L : E →L[ℝ] E) x := hD
    have he : f x = y := e.apply_symm_apply y
    rw [← he]
    apply (hf.contDiffAt.to_localInverse hL hn).congr_of_eventuallyEq
    filter_upwards [(hf.contDiffAt.hasStrictFDerivAt hL hn).eventually_right_inverse] with z hz
    exact (e.symm_apply_eq).mpr hz.symm
  exact ⟨⟨e,contMDiff_iff_contDiff.mpr hf,contMDiff_iff_contDiff.mpr hfi⟩,fun _ => rfl⟩

section
omit [FiniteDimensional ℝ E]
def Supported (g : E ≃ₘ[ℝ] E) : Prop :=
  ∃ L : Set E, IsCompact L ∧ ∀ x ∉ L, g x = x

def Moves (K : Set E) (f h : E → E) : Prop :=
  ∃ g : E ≃ₘ[ℝ] E, Supported g ∧ ∀ x ∈ K, g (f x) = h x

variable {K : Set E} {f g h : E → E}

theorem Moves.refl (K : Set E) (f : E → E) : Moves K f f :=
  ⟨Diffeomorph.refl 𝓘(ℝ,E) E ∞, ⟨∅,isCompact_empty,fun _ _ => rfl⟩,fun _ _ => rfl⟩

theorem Moves.trans (a : Moves K f g) (b : Moves K g h) : Moves K f h := by
  obtain ⟨u,⟨A,ha,hu⟩,hu'⟩ := a
  obtain ⟨v,⟨B,hb,hv⟩,hv'⟩ := b
  refine ⟨u.trans v,⟨A ∪ B,ha.union hb,?_⟩,?_⟩
  · intro x hx
    change v (u x) = _
    rw [hu x (fun h => hx (Or.inl h)),hv x (fun h => hx (Or.inr h))]
  · intro x hx
    change v (u (f x)) = _
    rw [hu' x hx,hv' x hx]

theorem Moves.symm (a : Moves K f g) : Moves K g f := by
  obtain ⟨u,⟨A,ha,hu⟩,hu'⟩ := a
  refine ⟨u.symm,⟨A,ha,?_⟩,?_⟩
  · intro x hx
    apply u.injective
    exact (u.apply_symm_apply _).trans (hu _ hx).symm
  · intro x hx
    rw [← hu' x hx,u.symm_apply_apply]

/-- The vertical derivative of the deformation tends uniformly to zero
on compact sets, because the deformation vanishes at the initial time. -/
theorem uniform_small (q : ℝ → E → E)
    (hq : ContDiff ℝ ∞ (fun p : ℝ × E => q p.1 p.2))
    (s : ℝ) (hz : ∀ x, q s x = 0) (hk : IsCompact K) :
    ∀ᶠ t in 𝓝 s, ∀ x ∈ K, ‖fderiv ℝ (q t) x‖ < 1/2 := by
  let F (p : ℝ × E) := q p.1 p.2
  have hD : Continuous (fun w : ℝ × E => fderiv ℝ (q w.1) w.2) := by
    have he : (fun w : ℝ × E => fderiv ℝ (q w.1) w.2) =
        fun w => (fderiv ℝ F w).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
      funext w
      exact (((hq.differentiable (by simp)) w).hasFDerivAt.comp _
        (hasFDerivAt_prodMk_right w.1 w.2)).fderiv
    rw [he]
    exact (hq.continuous_fderiv (by simp)).clm_comp continuous_const
  have hop := isOpen_lt hD.norm (continuous_const (y := (1/2:ℝ)))
  obtain ⟨U,V,hU,_,hs,hV,hh⟩ := generalized_tube_lemma (isCompact_singleton (x := s)) hk hop (by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = s at ht
    subst t
    change ‖fderiv ℝ (q s) x‖ < 1/2
    rw [show q s = fun _ => (0:E) from funext hz]
    simp)
  filter_upwards [hU.mem_nhds (hs (mem_singleton s))] with t ht x hx
  exact hh (show (t,x) ∈ U ×ˢ V from ⟨ht,hV hx⟩)

end

/-- Increment near any parameter. Cut off the difference from the
identity on the target side. The cutoff is fixed as the parameter varies. -/
theorem move_near (F : ℝ → E ≃ₘ[ℝ] E)
    (hs : ContDiff ℝ ∞ (fun z : ℝ × E => F z.1 z.2)) {K : Set E} (hk : IsCompact K) (s : ℝ) :
    ∀ᶠ t in 𝓝 s, Moves K (F s) (F t) := by
  have hL := hk.image (F s).continuous
  obtain ⟨U,hu,hk',_,hU⟩ := exists_open_between_and_isCompact_closure hL isOpen_univ (subset_univ _)
  obtain ⟨φ,hφ,_,he,h₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hu hL.isClosed hk'
  let q (t : ℝ) (x : E) := φ x • (F t ((F s).symm x) - x)
  have hq : ContDiff ℝ ∞ (fun p : ℝ × E => q p.1 p.2) :=
    (hφ.comp contDiff_snd).smul ((hs.comp (contDiff_fst.prodMk
      ((F s).symm.contDiff.comp contDiff_snd))).sub contDiff_snd)
  have hz (x : E) : q s x = 0 := by simp [q]
  have ho (t : ℝ) (x : E) (hx : x ∉ closure U) : q t x = 0 := by
    have h0 : φ x = 0 := notMem_support.mp (by rw [he]; exact fun h => hx (subset_closure h))
    simp [q,h0]
  filter_upwards [uniform_small q hq s hz hU] with t ht
  have hd (x : E) : ‖fderiv ℝ (q t) x‖ ≤ 1/2 := by
    by_cases hx : x ∈ closure U
    · exact (ht x hx).le
    have heq : q t =ᶠ[𝓝 x] (fun _ => (0:E)) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with u hu
      exact ho t u hu
    rw [heq.fderiv_eq]
    simp
  have hqt : ContDiff ℝ ∞ (q t) := hq.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨g,hg⟩ := small _ hqt hd
  refine ⟨g,⟨closure U,hU,?_⟩,?_⟩
  · intro x hx
    rw [hg,ho t x hx,add_zero]
  · intro x hx
    have ht' := (h₁ _).mp (mem_image_of_mem (F s) hx)
    simp [hg,q,ht']

/-- Compactly supported extension along a global path. The set of
reachable times is open and closed. Only the forward family has to
depend smoothly on time. -/
theorem extend (F : ℝ → E ≃ₘ[ℝ] E)
    (hs : ContDiff ℝ ∞ (fun z : ℝ × E => F z.1 z.2)) (h0 : ∀ x, F 0 x = x)
    {K : Set E} (hk : IsCompact K) :
    ∃ g : E ≃ₘ[ℝ] E, (∃ L : Set E, IsCompact L ∧ ∀ x ∉ L, g x = x) ∧
      ∀ x ∈ K, g x = F 1 x := by
  let S := {s : ℝ | Moves K (F 0) (F s)}
  have hs' : IsClopen S := by
    constructor
    · refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
      intro s ha
      filter_upwards [move_near F hs hk s] with t ht
      exact fun h => ha (Moves.trans h ht.symm)
    · apply isOpen_iff_mem_nhds.mpr
      intro s ha
      filter_upwards [move_near F hs hk s] with t ht
      exact Moves.trans ha ht
  have hu := hs'.eq_univ ⟨0,Moves.refl _ _⟩
  have he : (1:ℝ) ∈ S := by rw [hu]; trivial
  obtain ⟨g,hg,he⟩ := he
  exact ⟨g,hg,fun x hx => by simpa only [h0] using he x hx⟩

#print axioms small
#print axioms move_near
#print axioms extend
end Closing.BaseExtension

