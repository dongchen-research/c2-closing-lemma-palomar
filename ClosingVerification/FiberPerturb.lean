module

public import ClosingVerification.FiberJoint
public import ClosingVerification.FiberArrows

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Uniform C² control of the four chart equations on compact
subsets of their strict domains. The perturbations here are arbitrary
diffeomorphisms of the product of spheres in the ambient C² topology. -/
noncomputable section
open scoped Manifold ContDiff
open Filter Topology Set
namespace Closing.Local.Escape
open Global Angular

def localMap (q j : Bool) (g : Global.Diff) : Model → Model :=
  recover j ∘ g ∘ chart q

def CloseAt (ε : ℝ) (f F : Model → Model) (x : Model) : Prop :=
  ContDiffAt ℝ 2 f x ∧ dist (f x) (F x) < ε ∧
  dist (fderiv ℝ f x) (fderiv ℝ F x) < ε ∧
  dist (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ F) x) < ε

private theorem near_same {Y : Type} [MetricSpace Y] {f : Global.Diff × Model → Y}
    {g : Global.Diff} {x : Model} (h : ContinuousAt f (g,x)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in 𝓝 (g,x), dist (f z) (f (g,z.2)) < ε := by
  have hd : ContinuousAt (fun z : Global.Diff × Model => f (g,z.2)) (g,x) :=
    h.comp (f := fun z : Global.Diff × Model => (g,z.2)) (by fun_prop)
  exact (h.dist hd).eventually (gt_mem_nhds (by simpa only [dist_self] using he))

theorem close_chart (q j : Bool) (g : Global.Diff) {L : Set Model}
    (hl : IsCompact L) (hn : ∀ x ∈ L, g (chart q x) ∈ north) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ f : Global.Diff in 𝓝 g, ∀ x ∈ L,
      f (chart q x) ∈ north ∧ CloseAt ε (localMap q j f) (localMap q j g) x := by
  let A := {z : Global.Diff × Model | z.1 (chart q z.2) ∈ north ∧
    CloseAt ε (localMap q j z.1) (localMap q j g) z.2}
  have hi : {g} ×ˢ L ⊆ interior A := by
    rintro ⟨g',x⟩ ⟨ha,hx⟩
    change g' = g at ha
    subst g'
    have hj : Center.Joint (localMap q j) (g,x) := joint_chart q j x g (hn x hx)
    have hc : Continuous (fun z : Global.Diff × Model => z.1 (chart q z.2)) :=
      eval_cont.comp (continuous_fst.prodMk ((chart_cont q).comp continuous_snd))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hc.continuousAt (open_north.mem_nhds (hn x hx)),hj.smooth,
      near_same hj.value he,near_same hj.first he,near_same hj.second he] with z hz h₀ h₁ h₂ h₃
    exact ⟨hz,h₀,h₁,h₂,h₃⟩
  obtain ⟨U,V,ho,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton hl isOpen_interior hi
  filter_upwards [ho.mem_nhds (hu (mem_singleton g))] with f hf
  exact fun x hx => interior_subset (h (show (f,x) ∈ U ×ˢ V from ⟨hf,hv hx⟩))

theorem FilterData.perturb {s : Formulas} {H : Base ≃ₘ[ℝ] Base}
    {C : Fin 4 → Collar} {R : ℝ} {E : Sample.OutputEquiv}
    {K : Set Concrete.V} {δ : ℝ} (d : FilterData Fold.box s H C R E K δ)
    (a : Fold.Built s.rates H C) (i : Fin 4) {L : Set Model}
    (hl : IsCompact L) (hi : L ⊆ inner s R i) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g : Global.Diff in 𝓝 d.stage.map, ∀ x ∈ L,
      g (chart (source i) x) ∈ north ∧
      CloseAt ε (localMap (source i) (target i) g) (s.step i) x := by
  have hn (x : Model) (hx : x ∈ L) : d.stage.map (chart (source i) x) ∈ north := by
    have hh : d.stage.map (chart (source i) x) = chart (target i) (s.step i x) :=
      (d.local_step a i x (hi hx)).self_of_nhds
    rw [hh]
    exact chart_north _ _
  filter_upwards [close_chart (source i) (target i) d.stage.map hl hn he] with g hg
  intro x hx
  have h : localMap (source i) (target i) d.stage.map =ᶠ[𝓝 x] (s.step i) := by
    filter_upwards [d.local_step a i x (hi hx)] with y hy
    change d.stage.map (chart (source i) y) = chart (target i) (s.step i y) at hy
    simp only [localMap,Function.comp_apply,hy,recover_chart]
  obtain ⟨h₀,h₁⟩ := hg x hx
  unfold CloseAt at h₁
  rw [h.self_of_nhds,h.fderiv_eq,h.fderiv.fderiv_eq] at h₁
  exact ⟨h₀,h₁⟩

#print axioms FilterData.perturb

def reverseDiff (g : Global.Diff) : Global.Diff := ⟨g.homeo.symm,g.inverse,g.forward⟩

theorem reverse_cont : Continuous reverseDiff := by
  have hp : Continuous profile := continuous_induced_dom
  exact (continuous_induced_rng (f := profile) (g := reverseDiff)).mpr
    (hp.snd.prodMk hp.fst)

namespace FilterData
variable {s : Formulas} {H : Base ≃ₘ[ℝ] Base}
    {C : Fin 4 → Collar} {R : ℝ} {E : Sample.OutputEquiv}
    {K : Set Concrete.V} {δ : ℝ} (d : FilterData Fold.box s H C R E K δ)

theorem perturb_inverse (a : Fold.Built s.rates H C) (i : Fin 4) {L : Set Model}
    (hl : IsCompact L) (hi : L ⊆ inner s R i) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g : Global.Diff in 𝓝 d.stage.map, ∀ y ∈ s.step i '' L,
      g.homeo.symm (chart (target i) y) ∈ north ∧
      CloseAt ε (localMap (target i) (source i) (reverseDiff g)) (s.step i).symm y := by
  have ho (y : Model) (hy : y ∈ s.step i '' L) :
      (fun z => d.stage.map.homeo.symm (chart (target i) z)) =ᶠ[𝓝 y]
        (fun z => chart (source i) ((s.step i).symm z)) := by
    obtain ⟨x,hx,rfl⟩ := hy
    have hn : (s.step i).symm (s.step i x) ∈ inner s R i := by
      rw [(s.step i).symm_apply_apply]
      exact hi hx
    filter_upwards [(s.step i).symm.continuous.continuousAt
      ((inner_open s R i).mem_nhds hn)] with z hz
    apply d.stage.map.homeo.injective
    rw [Homeomorph.apply_symm_apply]
    have hf : d.stage.map (chart (source i) ((s.step i).symm z)) =
        chart (target i) (s.step i ((s.step i).symm z)) :=
      (d.local_step a i _ hz).self_of_nhds
    rw [hf,(s.step i).apply_symm_apply]
  have hn (y : Model) (hy : y ∈ s.step i '' L) :
      reverseDiff d.stage.map (chart (target i) y) ∈ north := by
    change d.stage.map.homeo.symm (chart (target i) y) ∈ north
    have he : d.stage.map.homeo.symm (chart (target i) y) =
        chart (source i) ((s.step i).symm y) := (ho y hy).self_of_nhds
    rw [he]
    exact chart_north _ _
  have ht := close_chart (target i) (source i) (reverseDiff d.stage.map)
    (hl.image (s.step i).continuous) hn he
  filter_upwards [(reverse_cont.tendsto d.stage.map).eventually ht] with g hg
  intro y hy
  have h : localMap (target i) (source i) (reverseDiff d.stage.map) =ᶠ[𝓝 y]
      (s.step i).symm := by
    filter_upwards [ho y hy] with z hz
    change recover (source i) (d.stage.map.homeo.symm (chart (target i) z)) = _
    change d.stage.map.homeo.symm (chart (target i) z) = chart (source i) ((s.step i).symm z) at hz
    rw [hz,recover_chart]
  obtain ⟨h₀,h₁⟩ := hg y hy
  unfold CloseAt at h₁
  rw [h.self_of_nhds,h.fderiv_eq,h.fderiv.fderiv_eq] at h₁
  exact ⟨h₀,h₁⟩


/-- One perturbation neighborhood controls both directions of each
of the four local maps, including all derivatives through order two. -/
theorem perturb_all (a : Fold.Built s.rates H C) (L : Fin 4 → Set Model)
    (hl : ∀ i, IsCompact (L i)) (hi : ∀ i, L i ⊆ inner s R i) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g : Global.Diff in 𝓝 d.stage.map, ∀ i,
      (∀ x ∈ L i, g (chart (source i) x) ∈ north ∧
        CloseAt ε (localMap (source i) (target i) g) (s.step i) x) ∧
      (∀ y ∈ s.step i '' L i, g.homeo.symm (chart (target i) y) ∈ north ∧
        CloseAt ε (localMap (target i) (source i) (reverseDiff g)) (s.step i).symm y) :=
  eventually_all.mpr fun i => (d.perturb a i (hl i) (hi i) he).and
    (d.perturb_inverse a i (hl i) (hi i) he)

end FilterData
#print axioms FilterData.perturb_all
end Closing.Local.Escape

