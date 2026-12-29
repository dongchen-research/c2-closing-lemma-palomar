module

public import ClosingVerification.FiberPerturb
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Strict domains for the four local formulas. A closed four-point
segment has both middle points in the strict strips. Compactness then
gives fixed domains for all sufficiently nearby diffeomorphisms. -/
noncomputable section
open scoped Manifold ContDiff
open Filter Set Topology
namespace Closing.Filtration.Regions

variable {X : Type} [TopologicalSpace X] (r : Regions X)

/-- On a closed segment, the neighbors rule out the boundaries of
the forward and backward escape regions at the middle point. -/
theorem strict_middle {g : X → X} (h : r.Strict g) {x : X}
    (hx : x ∈ closure r.safe) (hy : g x ∈ closure r.safe)
    (hz : g (g x) ∈ closure r.safe) :
    g x ∈ interior r.D ∧ g x ∉ closure r.E ∧
      g x ∉ closure r.F ∧ g x ∉ closure r.B := by
  have hs : r.safe ⊆ r.strips := fun _ hp => hp.1.1
  have hd : r.safe ⊆ r.D := fun _ hp => hp.1.1.1
  refine ⟨(h (g x)).1 (closure_mono hd hz),?_,?_,?_⟩
  · intro he
    obtain ⟨y,hy',hy''⟩ := mem_closure_iff.mp hx _ isOpen_interior ((h x).2.1 he)
    exact hy''.1.1.2 (interior_subset hy')
  · intro hf
    have ht := ((h (g x)).2.2.1 (closure_mono hs hy) (closure_mono hs hz)).1 hf
    obtain ⟨y,hy',hy''⟩ := mem_closure_iff.mp hz _ isOpen_interior ht
    exact hy''.1.2 (Or.inl (interior_subset hy'))
  · intro hb
    have ht := ((h x).2.2.1 (closure_mono hs hx) (closure_mono hs hy)).2 hb
    obtain ⟨y,hy',hy''⟩ := mem_closure_iff.mp hx _ isOpen_interior ht
    exact hy''.1.2 (Or.inr (interior_subset hy'))

end Closing.Filtration.Regions

namespace Closing.Local.Escape
open Angular Global Filtration

theorem Labels.strict_base {b : Box} (a : Labels b) {q : Bool} {x : Model}
    (hx : chart q x ∈ cylinder (b.strip q))
    (hd : chart q x ∈ interior (cylinder b.D))
    (he : chart q x ∉ closure (cylinder b.E)) :
    basePos q x ∈ interior (b.strip q) := by
  have hi : chart q x ∈ interior (cylinder (b.strip q)) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [mem_interior_iff_mem_nhds.mp hd,
      isClosed_closure.isOpen_compl.mem_nhds he,
      mem_interior_iff_mem_nhds.mp (a.inside q hx)] with y hy hn hq
    obtain ⟨j,hj⟩ := Labels.strip_cover (b := b) (x := y)
      (subset_closure ⟨hy,fun ht => hn (subset_closure ht)⟩)
    have hjq : j = q := (Labels.band_eq (a.inside j hj)).symm.trans hq
    rwa [← hjq]
  have hc : Continuous (fun p : Base => intoM (p,fiberPos q x)) :=
    fromPlane_cont.prodMk continuous_const
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hc.continuousAt (x := basePos q x)
    (mem_interior_iff_mem_nhds.mp hi)] with p hp
  exact cyl_spec.mp hp

theorem Labels.strict_fiber {b : Box} (a : Labels b) {q : Bool} {x : Model} {R : ℝ}
    (hx : chart q x ∈ cylinder (b.strip q))
    (hf : chart q x ∉ closure (a.liftCone (F R)))
    (hb : chart q x ∉ closure (a.liftCone (B R))) :
    ‖(x.1.2.2,x.2)‖ < R := by
  have hm : max (up q (coords (chart q x).2)) (down q (coords (chart q x).2)) <
      edge R (coords (chart q x).2) := by
    by_contra! he
    rcases le_total (up q (coords (chart q x).2)) (down q (coords (chart q x).2)) with h | h
    · rw [max_eq_right h] at he
      exact hb (subset_closure ((cone_iff (a.inside q hx)).mpr ⟨h,he⟩))
    · rw [max_eq_left h] at he
      exact hf (subset_closure ((cone_iff (a.inside q hx)).mpr ⟨h,he⟩))
  have hn : 0 < ‖raw q x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (raw_ne q x))
  have hc : coords (chart q x).2 = ‖raw q x‖⁻¹ • rawBlock q x := by
    change unpack (fiberPos q x).val = _
    rw [fiber_val,unpack_scale]
    exact congrArg (fun y : Block => ‖raw q x‖⁻¹ • y) (unpack_pack (rawBlock q x))
  rw [hc,up_mul hn,down_mul hn,edge_mul hn,← mul_max_of_nonneg _ _ hn.le,
    fiber_size,mul_lt_mul_iff_right₀ hn] at hm
  simpa only [edge,rawBlock,norm_one,mul_one] using hm

namespace FilterData
variable {s : Formulas} {H : Base ≃ₘ[ℝ] Base}
    {C : Fin 4 → Collar} {R : ℝ} {E : Sample.OutputEquiv}
    {K : Set Concrete.V} {δ : ℝ} (d : FilterData Fold.box s H C R E K δ)

/-- The point x is the source of the middle arrow. The two unlabelled
outer points serve only to rule out boundary contacts. -/
def segment (i : Fin 4) (g : Global.Diff) (x : M) : Prop :=
  g.homeo.symm x ∈ closure d.regions.safe ∧
  x ∈ closure (d.regions.safe ∩ d.labels.band (source i)) ∧
  g x ∈ closure (d.regions.safe ∩ d.labels.band (target i)) ∧
  g (g x) ∈ closure d.regions.safe

theorem segment_closed (i : Fin 4) :
    IsClosed {z : Global.Diff × M | d.segment i z.1 z.2} := by
  have h₀ : Continuous (fun z : Global.Diff × M => z.1.homeo.symm z.2) :=
    eval_cont.comp ((reverse_cont.comp continuous_fst).prodMk continuous_snd)
  have h₃ : Continuous (fun z : Global.Diff × M => z.1 (z.1 z.2)) :=
    eval_cont.comp (continuous_fst.prodMk eval_cont)
  exact (isClosed_closure.preimage h₀).inter <|
    (isClosed_closure.preimage continuous_snd).inter <|
    (isClosed_closure.preimage eval_cont).inter (isClosed_closure.preimage h₃)

private theorem index_eq {i j : Fin 4} (hs : source j = source i)
    (ht : target j = target i) : j = i := by
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

theorem segment_inner (a : Fold.Built s.rates H C) (hr : 0 < R)
    (i : Fin 4) {x : M} (hx : d.segment i d.stage.map x) :
    x ∈ north ∧ recover (source i) x ∈ inner s R i := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hx
  have hs : x ∈ closure d.regions.safe := closure_mono inter_subset_left h₁
  have ht : d.stage.map x ∈ closure d.regions.safe := closure_mono inter_subset_left h₂
  have hm := d.regions.strict_middle d.strict h₀
  simp only [Homeomorph.apply_symm_apply] at hm
  obtain ⟨hd,he,hf,hb⟩ := hm hs ht
  obtain ⟨hd',he',_⟩ := d.regions.strict_middle d.strict hs ht h₃
  have hl := d.labels.domain_bound d.stage C R hr h₁
  have hl' := d.labels.domain_bound d.stage C R hr h₂
  have hc : BaseConditions Fold.box d.stage.data.H C := by rw [d.base]; exact a.traps
  obtain ⟨j,p,hp,hj,hj',hxp,_⟩ := Labels.arrow hc hl.1 hl'.1
  have hji := index_eq hj hj'
  subst j
  have hn : x ∈ north := by
    refine ⟨?_,hl.2.1⟩
    rw [hxp]
    exact fromPlane_ne _
  let z := recover (source i) x
  have hz : chart (source i) z = x := chart_recover _ hn
  have hpos : basePos (source i) z = p := by
    have hh := congrArg intoCore (hz.trans hxp)
    simp only [chart,intoCore_M,Prod.mk.injEq] at hh
    exact hh.1
  have hy : chart (target i) (s.step i z) = d.stage.map x := by
    have hbound : Bounded Fold.box R (source i) z :=
      bounded_chart (by rw [hz]; exact hl)
    exact (d.step i z hbound (by rw [hpos]; exact hp)).symm.trans (congrArg d.stage.map hz)
  refine ⟨hn,?_,?_,?_⟩
  · exact d.labels.strict_base (q := source i) (x := z)
      (by rw [hz]; exact hl.1) (by rw [hz]; exact hd) (by rw [hz]; exact he)
  · exact d.labels.strict_base (q := target i) (x := s.step i z)
      (by rw [hy]; exact hl'.1) (by rw [hy]; exact hd') (by rw [hy]; exact he')
  · exact d.labels.strict_fiber (q := source i) (x := z)
      (by rw [hz]; exact hl.1) (by rw [hz]; exact hf) (by rw [hz]; exact hb)

theorem segment_compact (a : Fold.Built s.rates H C) (hr : 0 < R) (i : Fin 4) :
    IsCompact (recover (source i) '' {x | d.segment i d.stage.map x}) := by
  have hc : IsClosed {x | d.segment i d.stage.map x} :=
    (d.segment_closed i).preimage (continuous_const.prodMk continuous_id)
  exact hc.isCompact.image_of_continuousOn fun _ hx =>
    (recover_cont _ (d.segment_inner a hr i hx).1).continuousWithinAt

theorem segment_persist (i : Fin 4) (U V : Set M) (hu : IsOpen U) (hv : IsOpen V)
    (h : ∀ x, d.segment i d.stage.map x → x ∈ U ∧ d.stage.map x ∈ V) :
    ∀ᶠ g : Global.Diff in 𝓝 d.stage.map, ∀ x, d.segment i g x → x ∈ U ∧ g x ∈ V := by
  have ho := (d.segment_closed i).isOpen_compl.union ((hu.preimage
    (continuous_snd (X := Global.Diff))).inter (hv.preimage eval_cont))
  obtain ⟨u,v,hu',_,hp,hv,huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := d.stage.map)) (isCompact_univ (X := M)) ho (by
      rintro ⟨g,x⟩ ⟨hg,_⟩
      change g = d.stage.map at hg
      subst g
      by_cases hx : d.segment i d.stage.map x
      · exact Or.inr (h x hx)
      · exact Or.inl hx)
  filter_upwards [hu'.mem_nhds (hp (mem_singleton d.stage.map))] with g hg
  intro x hx
  exact (huv (show (g,x) ∈ u ×ˢ v from ⟨hg,hv (mem_univ _)⟩)).resolve_left
    (fun hh => hh hx)

/-- Finite polytopes around the individual points give a single compact
convex set between a compact set and an open convex neighborhood. -/
private theorem convex_between {A U : Set Model}
    (hc : IsCompact A) (ho : IsOpen U) (ha : A ⊆ U) (hu : Convex ℝ U) :
    ∃ L, IsCompact L ∧ Convex ℝ L ∧ A ⊆ interior L ∧ L ⊆ U := by
  classical
  let I := {u : Finset Model | convexHull ℝ (u : Set Model) ⊆ U}
  let V := fun u : Finset Model => interior (convexHull ℝ (u : Set Model))
  have hcover : A ⊆ ⋃ u ∈ I, V u := by
    intro x hx
    have nh : U ∈ 𝓝ˢ ({x} : Set Model) :=
      ho.mem_nhdsSet.mpr (singleton_subset_iff.mpr (ha hx))
    obtain ⟨u,h₁,h₂⟩ :=
      (convex_singleton (𝕜 := ℝ) x).exists_subset_interior_convexHull_finset_of_isCompact
        isCompact_singleton nh
    exact mem_iUnion₂_of_mem (i := u) h₂ (h₁ (mem_singleton x))
  obtain ⟨T,hT,hf,hc'⟩ := hc.elim_finite_subcover_image (b := I) (c := V)
    (fun _ _ => isOpen_interior) hcover
  let S := ⋃ u ∈ T, (u : Set Model)
  have hfin : S.Finite := hf.biUnion (fun u _ => u.finite_toSet)
  refine ⟨convexHull ℝ S,hfin.isCompact_convexHull ℝ,convex_convexHull ℝ _,?_,?_⟩
  · apply hc'.trans
    refine iUnion₂_subset fun u ht => interior_mono (convexHull_mono ?_)
    exact subset_iUnion₂ (s := fun u (_ : u ∈ T) => (u : Set Model)) u ht
  · apply convexHull_min _ hu
    exact iUnion₂_subset fun u ht => (subset_convexHull ℝ _).trans (hT ht)

private theorem strip_convex (q : Bool) : Convex ℝ (Fold.box.strip q) := by
  have hc : Convex ℝ (Speed.strip q) := by cases q <;> exact convex_Icc _ _
  have hi : Convex ℝ (Icc (-1 : ℝ) 1) := convex_Icc _ _
  intro x hx y hy a b ha hb hab
  refine ⟨hc hx.1 hy.1 ha hb hab, abs_le.mpr ?_, abs_le.mpr ?_⟩
  · exact hi (abs_le.mp hx.2.1) (abs_le.mp hy.2.1) ha hb hab
  · exact hi (abs_le.mp hx.2.2) (abs_le.mp hy.2.2) ha hb hab

private theorem flip_zero (z : Clock) : flip z 0 = -z 0 := rfl
private theorem flip_one (z : Clock) : flip z 1 = z 1 := rfl
private theorem e_zero : e 0 = 1 := rfl
private theorem e_one : e 1 = 0 := rfl
private theorem base_zero (q : Bool) (u : ℝ) (z : Clock) :
    Local.base q u z 0 = if q then u+14 else 2-u := by cases q <;> rfl
private theorem base_one (q : Bool) (u : ℝ) (z : Clock) :
    Local.base q u z 1 = if q then (2:ℝ)⁻¹ * z 0 else (32:ℝ)⁻¹ * (-z 0) := by
  cases q <;> rfl
private theorem base_two (q : Bool) (u : ℝ) (z : Clock) :
    Local.base q u z 2 = if q then (2:ℝ)⁻¹ * z 1 else (32:ℝ)⁻¹ * z 1 := by
  cases q <;> rfl

private theorem base_mix (q : Bool) (u v : ℝ) (z w : Clock)
    (a b : ℝ) (hab : a+b=1) :
    Local.base q (a • u + b • v) (a • z + b • w) =
      a • Local.base q u z + b • Local.base q v w := by
  apply PiLp.ext
  intro i
  cases q <;> fin_cases i <;>
    simp [base_zero,base_one,base_two,smul_eq_mul] <;> ring_nf <;> linarith

private theorem step_mix (s : Formulas) (i : Fin 4) (x y : Model)
    (a b : ℝ) (hab : a+b=1) :
    ((s.step i (a • x + b • y)).1.1,(s.step i (a • x + b • y)).1.2.1) =
      (a • (s.step i x).1.1 + b • (s.step i y).1.1,
       a • (s.step i x).1.2.1 + b • (s.step i y).1.2.1) := by
  let f (i : Fin 4) (x : Model) : ℝ × Clock :=
    ![(1+s.rates.σ*x.1.1,s.rates.σ⁻¹ • (x.1.2.1-e)),
      (-s.rates.b*x.1.1, s.rates.σ⁻¹ • flip x.1.2.1),
      (-6-x.1.1, flip (x.1.2.1 - (16:ℝ) • e)),
      (s.rates.σ*x.1.1, s.rates.b⁻¹ • rot x.1.2.1)] i
  have hf (i : Fin 4) (z : Model) :
      ((s.step i z).1.1,(s.step i z).1.2.1) = f i z := by fin_cases i <;> rfl
  change _ = a • ((s.step i x).1.1,(s.step i x).1.2.1) +
    b • ((s.step i y).1.1,(s.step i y).1.2.1)
  rw [hf,hf,hf]
  apply Prod.ext
  · fin_cases i <;> simp [f,smul_eq_mul] <;> ring_nf <;> linarith
  · funext j
    fin_cases i <;> fin_cases j <;> simp [f,e_zero,e_one,rot,flip_zero,flip_one,smul_eq_mul] <;>
      ring_nf <;> linarith [congrArg (fun r : ℝ => r*s.rates.σ⁻¹) hab]

theorem inner_convex (s : Formulas) (R : ℝ) (i : Fin 4) : Convex ℝ (inner s R i) := by
  intro x hx y hy a b ha hb hab
  have ht := step_mix s i x y a b hab
  rw [Prod.mk.injEq] at ht
  refine ⟨?_,?_,?_⟩
  · change Local.base (source i) (a • x.1.1 + b • y.1.1) (a • x.1.2.1 + b • y.1.2.1) ∈ _
    rw [base_mix _ _ _ _ _ a b hab]
    exact (strip_convex _).interior hx.1 hy.1 ha hb hab
  · unfold basePos
    rw [ht.1,ht.2,base_mix _ _ _ _ _ a b hab]
    exact (strip_convex _).interior hx.2.1 hy.2.1 ha hb hab
  · have hb' := convex_ball (0 : (ℝ × Y) × Y) R
    have h₁ : (x.1.2.2,x.2) ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball,dist_zero_right]; exact hx.2.2
    have h₂ : (y.1.2.2,y.2) ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball,dist_zero_right]; exact hy.2.2
    have h := hb' h₁ h₂ ha hb hab
    rw [Metric.mem_ball,dist_zero_right] at h
    exact h

theorem segment_window (a : Fold.Built s.rates H C) (hr : 0 < R)
    (i : Fin 4) :
    ∃ L, IsCompact L ∧ Convex ℝ L ∧ L ⊆ inner s R i ∧
      ∀ᶠ g : Global.Diff in 𝓝 d.stage.map, ∀ x, d.segment i g x →
        x ∈ chart (source i) '' interior L ∧
        g x ∈ chart (target i) '' (s.step i '' interior L) := by
  have hi : recover (source i) '' {x | d.segment i d.stage.map x} ⊆ inner s R i := by
    rintro _ ⟨x,hx,rfl⟩
    exact (d.segment_inner a hr i hx).2
  obtain ⟨L,hl,hv,ha,hu⟩ := convex_between (d.segment_compact a hr i) (inner_open s R i) hi
    (inner_convex s R i)
  refine ⟨L,hl,hv,hu,d.segment_persist i _ _ (chart_open _ _ isOpen_interior)
    (chart_open _ _ ((s.step i).toHomeomorph.isOpenMap _ isOpen_interior)) ?_⟩
  intro x hx
  have hn := (d.segment_inner a hr i hx).1
  have hz : recover (source i) x ∈ interior L := ha (mem_image_of_mem _ hx)
  refine ⟨⟨_,hz,chart_recover _ hn⟩,_,mem_image_of_mem (s.step i) hz,?_⟩
  exact (d.local_step a i _ (hu (interior_subset hz))).self_of_nhds.symm.trans
    (congrArg d.stage.map (chart_recover _ hn))

/-- The predecessor is safe even when the chosen iterate is zero. -/
theorem periodic_segment {g : Global.Diff} (hg : d.regions.Strict (g : M → M))
    {x : M} (hx : x ∈ d.regions.O) {N : ℕ} (hn : 0 < N)
    (hper : Function.IsPeriodicPt (g : M → M) N x) (n : ℕ) (i : Fin 4)
    (hs : d.regions.side (g^[n] x) = source i)
    (ht : d.regions.side (g (g^[n] x)) = target i) :
    d.segment i g (g^[n] x) := by
  have hh := (d.regions.filter_period hg d.inside d.marked hx hn hper).2
  have hp : g.homeo.symm (g^[n] x) = g^[n+N-1] x := by
    apply g.homeo.injective
    rw [Homeomorph.apply_symm_apply,← Function.iterate_succ_apply' (g : M → M) (n+N-1) x,
      show (n+N-1).succ = n+N by omega, Function.iterate_add_apply,hper.eq]
  refine ⟨?_,subset_closure ⟨(hh n).1,hs⟩,subset_closure ⟨(hh n).2.1,ht⟩,?_⟩
  · rw [hp]
    exact subset_closure (hh _).1
  · rw [← Function.iterate_succ_apply' (g : M → M) n x]
    exact subset_closure (hh _).2.1

/-- A single family of compact convex windows works at every period
and every time, for both the forward and inverse perturbation estimates. -/
theorem periodic_windows (a : Fold.Built s.rates H C) (hr : 0 < R) :
    ∃ L : Fin 4 → Set Model, (∀ i, IsCompact (L i)) ∧ (∀ i, Convex ℝ (L i)) ∧
      (∀ i, L i ⊆ inner s R i) ∧
      ∀ᶠ g : Global.Diff in 𝓝 d.stage.map, ∀ x ∈ d.regions.O,
        ∀ N, 0 < N → Function.IsPeriodicPt (g : M → M) N x →
        ∀ n i, d.regions.side (g^[n] x) = source i →
          d.regions.side (g (g^[n] x)) = target i →
          g^[n] x ∈ chart (source i) '' interior (L i) ∧
          g (g^[n] x) ∈ chart (target i) '' (s.step i '' interior (L i)) := by
  choose L hl hv hi hw using d.segment_window a hr
  refine ⟨L,hl,hv,hi,?_⟩
  have hp := d.regions.persist (fun g : Global.Diff => (g : M → M)) eval_cont
    (p := d.stage.map) d.strict
  filter_upwards [hp,eventually_all.mpr hw] with g hg h
  exact fun x hx N hn hper n i hs ht => h i _ (d.periodic_segment hg hx hn hper n i hs ht)

/-- In particular, the two-jet estimates hold at the actual source and
target of every arrow, without any bound on the period. -/
theorem periodic_perturb (a : Fold.Built s.rates H C) (hr : 0 < R)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g : Global.Diff in 𝓝 d.stage.map, ∀ x ∈ d.regions.O,
      ∀ N, 0 < N → Function.IsPeriodicPt (g : M → M) N x →
      ∀ n i, d.regions.side (g^[n] x) = source i →
        d.regions.side (g (g^[n] x)) = target i →
        ∃ z ∈ inner s R i, ∃ w ∈ s.step i '' inner s R i,
          chart (source i) z = g^[n] x ∧ chart (target i) w = g (g^[n] x) ∧
          localMap (source i) (target i) g z = w ∧
          localMap (target i) (source i) (reverseDiff g) w = z ∧
          CloseAt ε (localMap (source i) (target i) g) (s.step i) z ∧
          CloseAt ε (localMap (target i) (source i) (reverseDiff g)) (s.step i).symm w := by
  obtain ⟨L,hl,_,hi,hw⟩ := d.periodic_windows a hr
  filter_upwards [hw,d.perturb_all a L hl hi he] with g hg h
  intro x hx N hn hper n i hs ht
  obtain ⟨⟨z,hz,h₁⟩,⟨w,hw',h₂⟩⟩ := hg x hx N hn hper n i hs ht
  have hz' := interior_subset hz
  have hw'' : w ∈ s.step i '' L i := image_mono interior_subset hw'
  refine ⟨z,hi i hz',w,image_mono (hi i) hw'',h₁,h₂,?_,?_,
    ((h i).1 z hz').2,((h i).2 w hw'').2⟩
  · change recover (target i) (g (chart (source i) z)) = w
    rw [h₁,← h₂,recover_chart]
  · change recover (source i) (g.homeo.symm (chart (target i) w)) = z
    rw [h₂,Homeomorph.symm_apply_apply,← h₁,recover_chart]

#print axioms periodic_perturb
#print axioms segment_window
#print axioms periodic_windows
end FilterData
end Closing.Local.Escape
