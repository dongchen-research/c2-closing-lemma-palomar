module

public import ClosingVerification.StripGate
public import ClosingVerification.RegularFamily
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Extend the mixed switch equations off a common compact set of actual
arrows before taking the inverse. The extended solve works on the whole
coordinate space. Its germ has the same center as the local inverse.
Thus no comparison of the size of a local inverse neighborhood with the
first clock amplitude is needed. -/
noncomputable section
open Filter Set Topology Function Metric
open scoped NNReal ContDiff Manifold
namespace Closing.StripDomain
open Angular Local Local.Escape Local.Escape.FilterData Mixed Center Global
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

section GlobalInverse
variable {P E : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : P} {F : P → E → E}

theorem inverse_uniform {K : Set E} (hK : IsCompact K)
    (hj : Saddle.RegularAt p F) (h₀ : F p = id)
    (hk : ∀ q, ∀ x ∉ K, F q x = x) :
    ∃ u : P → E → E, Saddle.RegularAt p u ∧ u p = id ∧
    ∀ᶠ q in 𝓝 p, LeftInverse (u q) (F q) ∧ RightInverse (u q) (F q) := by
  let D := fun q x => x - F q x
  have hr : Saddle.RegularAt p D := (Saddle.RegularAt.const contDiff_id).sub hj
  have hD : D p = 0 := by funext x; simp [D,h₀]
  have h₁ : ∀ᶠ q in 𝓝 p, ∀ x ∈ K, ContDiffAt ℝ 2 (D q) x ∧
      ‖fderiv ℝ (D q) x‖ < 1/2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have he : ‖fderiv ℝ (D p) x‖ < 1/2 := by rw [hD]; simp
    exact (hr x).smooth.and ((hr x).first.norm.eventually (gt_mem_nhds he))
  have h₂ : ∀ᶠ q in 𝓝 p, ∃ u : E → E,
      LeftInverse u (F q) ∧ RightInverse u (F q) ∧
      ∀ x y, dist (u x) (u y) ≤ 2*dist x y := by
    filter_upwards [h₁] with q hq
    have hd (x : E) : ContDiffAt ℝ 2 (D q) x ∧ ‖fderiv ℝ (D q) x‖ ≤ 1/2 := by
      by_cases hx : x ∈ K
      · exact ⟨(hq x hx).1,(hq x hx).2.le⟩
      have hz : D q =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact sub_eq_zero.mpr (hk q y hy).symm
      rw [hz.fderiv_eq]
      exact ⟨contDiffAt_const.congr_of_eventuallyEq hz,by simp⟩
    have hs : ContDiff ℝ 2 (D q) := contDiff_iff_contDiffAt.mpr fun x => (hd x).1
    have hl : ContractingWith (1/2 : ℝ≥0) (D q) :=
      ⟨by norm_num,lipschitzWith_of_nnNorm_fderiv_le (hs.differentiable (by decide))
        (fun x => by exact_mod_cast (hd x).2)⟩
    obtain ⟨u,_,hu,hv⟩ := Saddle.inverse_contraction _ hs hl
    refine ⟨u,fun x => (hu _ _).mpr (sub_add_cancel _ _).symm,?_,?_⟩
    · intro y
      have he : u y = u y - F q (u y) + y := (hu y (u y)).mp rfl
      simpa using (sub_eq_iff_eq_add'.mpr he)
    · intro x y
      have h := hv x y
      norm_num at h
      linarith
  classical
  let u := fun q => invFun (F q)
  have hinv : ∀ᶠ q in 𝓝 p, LeftInverse (u q) (F q) ∧ RightInverse (u q) (F q) ∧
      ∀ x y, dist (u q x) (u q y) ≤ 2*dist x y := by
    filter_upwards [h₂] with q hq
    obtain ⟨v,hv,hv',hd⟩ := hq
    have hi : u q = v := (leftInverse_invFun hv.injective).eq_rightInverse hv'
    rw [hi]
    exact ⟨hv,hv',hd⟩
  have hu : u p = id := by
    funext x
    have h := hinv.self_of_nhds.1 x
    rwa [h₀] at h
  refine ⟨u,?_,hu,hinv.mono fun _ h => ⟨h.1,h.2.1⟩⟩
  intro x
  apply inverse_joint (hj (u p x))
  · rw [h₀]
    exact ⟨ContinuousLinearEquiv.refl ℝ E,(hasFDerivAt_id _).fderiv.symm⟩
  · have ht : Tendsto (fun z : P × E => (z.1,x)) (𝓝 (p,x)) (𝓝 (p,x)) :=
      continuousAt_fst.prodMk_nhds tendsto_const_nhds
    have hc : ContinuousAt (fun z : P × E => F z.1 x) (p,x) := (hj x).value.tendsto.comp ht
    have hd : Tendsto (fun z : P × E => 2 * dist z.2 (F z.1 x)) (𝓝 (p,x)) (𝓝 0) := by
      simpa [h₀] using! ((continuousAt_const (y := (2:ℝ))).mul (continuousAt_snd.dist hc)).tendsto
    rw [ContinuousAt,hu]
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hd
    filter_upwards [continuousAt_fst.eventually hinv] with z hz
    have ht' := hz.2.2 z.2 (F z.1 x)
    rwa [hz.1 x] at ht'
  · filter_upwards [continuousAt_fst.eventually hinv] with z hz
    exact ⟨hz.2.1 _,Eventually.of_forall (fun y => hz.1 y)⟩

#print axioms inverse_uniform
end GlobalInverse


section Extension

def undo (z : Model) : Model :=
  ((z.1.1,Local.flip (z.1.2.1 - (16:ℝ) • Local.e),z.1.2.2),z.2)

theorem undo_prep (z : Model) : undo (prep z) = z := by simp [undo,prep]
theorem prep_undo (z : Model) : prep (undo z) = z := by simp [undo,prep]

theorem undo_smooth : ContDiff ℝ 2 undo :=
  (contDiff_fst.fst.prodMk
    (((smooth_flip.of_le (by simp)).comp (contDiff_fst.snd.fst.sub contDiff_const)).prodMk
     contDiff_fst.snd.snd)).prodMk contDiff_snd

variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s) (C : Frame (nominal a p))

theorem local_read (z : Model) (hz : prep z ∈ inner (form a p) R 2) :
    Joint C.read (nominal a p,z) ∧ C.read (nominal a p) z = (form a p).step 2 (prep z) := by
  have h := ((a.member p).local_step a.base 2 (prep z) hz).self_of_nhds
  change nominal a p (chart false (prep z)) = chart true _ at h
  have ho : nominal a p (chart false (prep z)) ∈ north := h.symm ▸ chart_north _ _
  have hp : Joint (fun _ : Global.Diff => prep) (nominal a p,z) :=
    Joint.const (prep_smooth.contDiffAt.of_le (by decide))
  have hh : Joint (localMap false true) (nominal a p,(C.P (nominal a p)).symm (prep z)) := by
    rw [C.P_id]
    exact joint_chart false true (prep z) (nominal a p) ho
  refine ⟨((hp.comp (C.P_reg (prep z))).comp hh).comp (C.Q_reg _),?_⟩
  rw [C.nominal_read,Mixed.read,h,recover_chart]

abbrev Map := Global.Diff → Model → Model

def replace (F : Map) (g : Global.Diff) (z : Model) := keep z + takeQ (F g z)

structure Extension where
  read : Map
  u : Map
  U : Set Model
  opens : IsOpen U
  contains : prep 0 ∈ U
  regular : Saddle.RegularAt (nominal a p) read
  inverse : Saddle.RegularAt (nominal a p) u
  agrees : ∀ g z, prep z ∈ U → read g z = C.read g z
  reference : ∀ z, read (nominal a p) z = (form a p).step 2 (prep z)
  identity : u (nominal a p) = id
  solves : ∀ᶠ g in 𝓝 (nominal a p),
    LeftInverse (u g) (replace read g) ∧ RightInverse (u g) (replace read g)

/-- An extension on an arbitrarily prescribed compact set of switch
sources. The cutoff acts in the straightened source coordinates.
Its only role outside the switch is to keep the mixed solve global. -/
theorem extend {L : Set Model} (hc : IsCompact L) (hi : L ⊆ inner (form a p) R 2) :
    ∃ e : Extension a p C, L ⊆ e.U := by
  let V := inner (form a p) R 2
  have ho : IsOpen V := inner_open _ _ _
  have hv : Convex ℝ V := inner_convex _ _ _
  have h₀ : prep 0 ∈ V := zero_inner (form a p) (zero_lt_one.trans_le a.radius)
  obtain ⟨U,hU,hsub,hcl,hc'⟩ := exists_open_between_and_isCompact_closure
    (hc.insert (prep 0)) ho (insert_subset h₀ hi)
  obtain ⟨W,hW,hs,hw,hw'⟩ := exists_open_between_and_isCompact_closure hc' ho hcl
  obtain ⟨χ,hχ,hr,hχs,hχk⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    hW hc'.isClosed hs
  let π := fun x => (1-χ x) • prep 0 + χ x • x
  have hp : ContDiff ℝ 2 π :=
    ((contDiff_const.sub hχ).smul contDiff_const).add (hχ.smul contDiff_id)
  have hzero (x : Model) (hx : x ∉ W) : χ x = 0 := notMem_support.mp (by rwa [hχs])
  have hm (x : Model) : π x ∈ V := by
    by_cases hx : x ∈ W
    · have ht := hr (mem_range_self x)
      exact hv h₀ (hw (subset_closure hx)) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    · simpa only [π,hzero x hx,sub_zero,one_smul,zero_smul,add_zero] using h₀
  let S := (form a p).step 2
  have hS : ContDiff ℝ 2 S :=
    (contMDiff_iff_contDiff.mp S.contMDiff).of_le (by simp)
  let D : Map := fun g x => χ x • (C.read g (undo (π x)) - S (π x))
  let F : Map := fun g z => S (prep z) + D g (prep z)
  have hD : Saddle.RegularAt (nominal a p) D := by
    have hF : Saddle.RegularAt (nominal a p) (fun g x => C.read g (undo (π x))) := by
      intro x
      have h := local_read a p C (undo (π x)) (by rw [prep_undo]; exact hm x)
      exact (Joint.const (P := Global.Diff) (b := (nominal a p,x))
        (undo_smooth.comp hp).contDiffAt).comp h.1
    exact ((Saddle.RegularAt.const hχ).pair (hF.sub (Saddle.RegularAt.const (hS.comp hp)))).post
      (g := fun q : ℝ × Model => q.1 • q.2) (contDiff_fst.smul contDiff_snd)
  have hF : Saddle.RegularAt (nominal a p) F :=
    ((Saddle.RegularAt.const hS).add hD).pre (prep_smooth.of_le (by simp))
  have hnom (z : Model) : F (nominal a p) z = S (prep z) := by
    have he := (local_read a p C (undo (π (prep z)))
      (by rw [prep_undo]; exact hm _)).2
    rw [prep_undo] at he
    simp [F,D,he,S]
  have hR : Saddle.RegularAt (nominal a p) (replace F) :=
    (Saddle.RegularAt.const (keep_smooth.of_le (by simp))).add
      (hF.post (takeQ_smooth.of_le (by simp)))
  have hR₀ : replace F (nominal a p) = id := by
    funext z
    rw [replace,hnom]
    exact replace_eq _ _
  have hK (g : Global.Diff) (z : Model) (hz : z ∉ undo '' closure W) :
      replace F g z = z := by
    have h : prep z ∉ W := fun h => hz ⟨prep z,subset_closure h,undo_prep z⟩
    simp only [replace,F,D,hzero _ h,zero_smul,add_zero]
    exact replace_eq _ _
  obtain ⟨u,hu,hid,hsol⟩ := inverse_uniform (hw'.image undo_smooth.continuous) hR hR₀ hK
  have hag (g : Global.Diff) (z : Model) (hz : prep z ∈ U) : F g z = C.read g z := by
    have h1 := (hχk _).mp (subset_closure hz)
    simp [F,D,π,h1,undo_prep]
  exact ⟨⟨F,u,U,hU,hsub (mem_insert _ _),hF,hu,hag,hnom,hid,hsol⟩,
    fun x hx => hsub (mem_insert_of_mem _ hx)⟩

#print axioms extend
end Extension


section Coverage
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s) (C : Frame (nominal a p))

/-- Every switch arrow of every sufficiently nearby periodic orbit
meeting the marked set. This includes length-one visits. -/
def SwitchArrow (g : Global.Diff) (x : M) : Prop :=
  ∃ y ∈ (a.member p).regions.O, ∃ N, 0 < N ∧ IsPeriodicPt (g : M → M) N y ∧
    ∃ j, g^[j] y = x ∧ (a.member p).regions.side x = false ∧
      (a.member p).regions.side (g x) = true

theorem covers (hP : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g))) :
    ∃ (e : Extension a p C) (L : Set Model), IsCompact L ∧
    ∀ᶠ g in 𝓝 (nominal a p), ∀ x, SwitchArrow a p g x →
      ∃ z ∈ L, prep z ∈ e.U ∧
      prep z = C.P g (recover false x) ∧ e.read g z = C.Q g (recover true (g x)) ∧
      e.read g z = C.read g z ∧ e.u g (C.replace g z) = z := by
  obtain ⟨L,hL,_,hi,hw⟩ := (a.member p).periodic_windows a.base
    (zero_lt_one.trans_le a.radius)
  obtain ⟨e,he⟩ := extend a p C (hL 2) (hi 2)
  obtain ⟨V,hV,hsub,hh,hc⟩ := exists_open_between_and_isCompact_closure (hL 2) e.opens he
  have hstay : ∀ᶠ g in 𝓝 (nominal a p), ∀ y ∈ L 2, C.P g y ∈ V := by
    apply (hL 2).eventually_forall_of_forall_eventually
    intro y hy
    have h : C.P (nominal a p) y ∈ V := by rw [C.P_id]; exact hsub hy
    exact (hP y).value (hV.mem_nhds h)
  refine ⟨e,undo '' closure V,hc.image undo_smooth.continuous,?_⟩
  filter_upwards [hw,hstay,e.solves] with g hg hu hs x hx
  obtain ⟨y,hy,N,hN,hper,j,rfl,h₁,h₂⟩ := hx
  obtain ⟨w,hw',h₃⟩ := (hg y hy N hN hper j 2 h₁ h₂).1
  change chart false w = _ at h₃
  have hr : recover false (g^[j] y) = w := by rw [← h₃,recover_chart]
  let z := undo (C.P g w)
  have hz : prep z = C.P g w := prep_undo _
  have hz' : prep z ∈ e.U := by rw [hz]; exact hh (subset_closure (hu w (interior_subset hw')))
  have hs' := e.agrees g z hz'
  refine ⟨z,⟨_,subset_closure (hu w (interior_subset hw')),rfl⟩,hz',by rw [hr,hz],?_,hs',?_⟩
  · rw [hs',Frame.read,hz,Equiv.symm_apply_apply]
    change C.Q g (recover true (g (chart false w))) = _
    rw [h₃]
  · have hi' := hs.1 z
    rw [replace,hs'] at hi'
    exact hi'

#print axioms covers
end Coverage


namespace Extension
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    (e : Extension a p C)

def full (g : Global.Diff) (x : Angular.V × Angular.Y) : Angular.Y :=
  (e.read g (e.u g (Solution.insert (s^4) x))).1.2.2.2

def scalar (g : Global.Diff) (x : Angular.V) : Angular.Y := e.full g (x,0)

theorem full_regular : Saddle.RegularAt (nominal a p) e.full := by
  have hi : ContDiff ℝ 2 (Solution.insert (s^4)) :=
    (((smooth_physical _).comp contDiff_fst).prodMk contDiff_snd).of_le (by simp)
  exact ((e.regular.comp e.inverse).pre hi).post
    (g := fun x : Model => x.1.2.2.2) (by fun_prop)

theorem full_reference (x : Angular.V × Angular.Y) :
    e.full (nominal a p) x = d.system.G x.1 - x.2 := by
  rw [full,e.reference,e.identity,id,step_eq]
  change Gph d.B (s^4) (Local.physical (s^4) x.1) - x.2 = _
  rw [Gph,inverse_physical (by linarith [a.scale.shift])]
  rfl

theorem scalar_regular : Saddle.RegularAt (nominal a p) e.scalar :=
  e.full_regular.pre (g := fun x : Angular.V => (x,0)) (contDiff_id.prodMk contDiff_const)

theorem scalar_reference : e.scalar (nominal a p) = d.system.G := by
  funext x
  rw [scalar,e.full_reference,sub_zero]

/-- Taylor expansion on the entire unscaled box, not just near zero. -/
theorem domain (r : ℝ) (hr : 0 < r) :
    Center.Domain d (nominal a p) e.scalar (closedBall 0 r) := by
  refine ⟨isCompact_closedBall _ _,convex_closedBall _ _,
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr),?_⟩
  intro x _
  have h := e.scalar_regular x
  exact ⟨Eventually.of_forall (congrFun e.scalar_reference),h.second,
    h.smooth.mono fun _ hx => ⟨first_diff hx, second_diff hx⟩⟩

theorem full_switch {g : Global.Diff} (hs : LeftInverse (e.u g) (replace e.read g))
    (z : Model) (hz : prep z ∈ e.U) :
    e.full g (StripGate.mixedInput C g (s^4) z,z.2) = (C.read g z).1.2.2.2 := by
  have hi : Solution.insert (s^4) (StripGate.mixedInput C g (s^4) z,z.2) = replace e.read g z := by
    refine Prod.ext ?_ ?_
    · change Local.physical _ (Local.inverse _ (C.replace g z).1) = _
      rw [Local.physical_inverse (by linarith [a.scale.shift]) _,replace,e.agrees g z hz]
      rfl
    · rw [replace,pack_eq]
      rfl
  rw [full,hi,hs z,e.agrees g z hz]

/-- At the nominal map, subtracting the value at the zero free end
leaves just minus the other free end. -/
def delta (g : Global.Diff) (x : Angular.V × Angular.Y) :=
  e.full g x - e.scalar g x.1

theorem delta_regular : Saddle.RegularAt (nominal a p) e.delta :=
  e.full_regular.sub (e.scalar_regular.pre contDiff_fst)

theorem delta_derivative (x : Angular.V × Angular.Y) :
    ‖fderiv ℝ (e.delta (nominal a p)) x‖ ≤ 1 := by
  have ht : e.delta (nominal a p) = fun z => -z.2 := by
    funext z
    rw [delta,e.full_reference,e.scalar_reference]
    abel
  have hh := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).neg
  rw [ht]
  change ‖fderiv ℝ (-(@Prod.snd Angular.V Angular.Y)) x‖ ≤ 1
  rw [hh.fderiv,norm_neg]
  exact ContinuousLinearMap.norm_snd_le _ _ _

theorem residual (r : ℝ) :
    ∀ᶠ g in 𝓝 (nominal a p), ∀ x : Angular.V, ∀ y : Angular.Y, ‖(x,y)‖ ≤ r →
      ‖e.scalar g x‖ ≤ ‖e.full g (x,y)‖ + 2*‖y‖ := by
  have h : ∀ᶠ g in 𝓝 (nominal a p), ∀ z ∈ closedBall (0 : Angular.V × Angular.Y) r,
      ContDiffAt ℝ 2 (e.delta g) z ∧ ‖fderiv ℝ (e.delta g) z‖ < 2 := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro z _
    exact (e.delta_regular z).smooth.and ((e.delta_regular z).first.norm.eventually
      (gt_mem_nhds ((e.delta_derivative z).trans_lt (by norm_num))))
  filter_upwards [h] with g hg x y hx
  have h₁ : (x,y) ∈ closedBall (0 : Angular.V × Angular.Y) r := by rwa [mem_closedBall,dist_zero_right]
  have h₂ : (x,0) ∈ closedBall (0 : Angular.V × Angular.Y) r := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact (le_max_left _ ‖y‖).trans hx
  have hh := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => first_diff (hg z hz).1) (fun z hz => (hg z hz).2.le) h₂ h₁
  have he : ‖(x,y) - (x,(0 : Angular.Y))‖ = ‖y‖ := by simp [Prod.norm_def]
  have hz : e.delta g (x,0) = 0 := sub_self _
  rw [hz,sub_zero,he,delta] at hh
  exact (norm_le_norm_sub_add (e.scalar g x) (e.full g (x,y))).trans
    (by rw [norm_sub_rev]; linarith)

#print axioms domain
#print axioms full_switch
#print axioms residual

end Extension


namespace Extension
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    (e : Extension a p C) (c : Solution a p C)

/-- Agreement with an arbitrary local branch on a neighborhood of the
nominal point. The extension therefore keeps the original chosen seed. -/
theorem germ :
    ∀ᶠ q : Global.Diff × Angular.V in 𝓝 (nominal a p,0),
      e.scalar q.1 q.2 = measure C (s^4) c.u q.1 q.2 := by
  have hz : Tendsto (fun q : Global.Diff × Angular.V => (q.1,atZero (s^4) q.2))
      (𝓝 (nominal a p,0)) (𝓝 (nominal a p,(0 : Model))) := by
    have h := ((atZero_smooth (s^4)).continuous.tendsto 0)
    rw [atZero_zero] at h
    exact continuousAt_fst.prodMk_nhds (h.comp continuousAt_snd)
  have hl : Tendsto (fun q : Global.Diff × Model => c.u q.1 q.2)
      (𝓝 (nominal a p,0)) (𝓝 0) := by
    have h := c.joint.value.tendsto
    simpa only [c.branch.self_of_nhds,id] using h
  have hpre : Tendsto (fun q : Global.Diff × Angular.V => prep (c.u q.1 (atZero (s^4) q.2)))
      (𝓝 (nominal a p,0)) (𝓝 (prep 0)) := (prep_smooth.continuous.tendsto 0).comp (hl.comp hz)
  filter_upwards [hz.eventually c.solves,continuousAt_fst.eventually e.solves,
    hpre (e.opens.mem_nhds e.contains)] with q hq hs hu
  let w := atZero (s^4) q.2
  have he := e.agrees q.1 (c.u q.1 w) hu
  have hi : replace e.read q.1 (c.u q.1 w) = w := by
    rw [replace,he]
    exact hq.1
  have hh : e.u q.1 w = c.u q.1 w := (congrArg (e.u q.1) hi).symm.trans (hs.1 _)
  change (e.read q.1 (e.u q.1 w)).1.2.2.2 = (C.read q.1 (c.u q.1 w)).1.2.2.2
  rw [hh,he]

theorem same_center :
    ∃ w : Center.Result d (nominal a p) e.scalar,
      w.shift = c.recentered.shift ∧ w.J = c.recentered.J ∧
      w.μ =ᶠ[𝓝 (nominal a p)] c.recentered.μ := by
  let f := nominal a p
  let v := fun g => axis (c.recentered.shift g)
  have hv : Tendsto v (𝓝 f) (𝓝 0) := by
    have h := (axis.continuous.continuousAt.comp c.recentered.cont.1).tendsto
    simpa only [Function.comp_apply,c.recentered.at_zero.1,map_zero] using! h
  have hp : Tendsto (fun g => (g,v g)) (𝓝 f) (𝓝 (f,0)) :=
    tendsto_id.prodMk_nhds hv
  have h₀ : Tendsto (fun g => (g,(0 : Angular.V))) (𝓝 f) (𝓝 (f,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hlocal {z : Global.Diff → Angular.V}
      (ht : Tendsto (fun g => (g,z g)) (𝓝 f) (𝓝 (f,0))) :
      ∀ᶠ g in 𝓝 f, e.scalar g =ᶠ[𝓝 (z g)] measure C (s^4) c.u g := by
    filter_upwards [ht.eventually (eventually_eventually_nhds.mpr (e.germ c))] with g hg
    have h : Tendsto (fun x => (g,x)) (𝓝 (z g)) (𝓝 (g,z g)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact h.eventually hg
  have hμ : (fun g => e.scalar g (v g)) =ᶠ[𝓝 f] c.recentered.μ := by
    filter_upwards [hlocal hp] with g hg
    exact hg.eq_of_nhds.trans (c.recentered.value g)
  refine ⟨⟨c.recentered.shift,fun g => e.scalar g (v g),c.recentered.J,?_,?_,fun _ => rfl,?_,?_⟩,
    rfl,rfl,hμ⟩
  · exact ⟨c.recentered.at_zero.1,hμ.eq_of_nhds.trans c.recentered.at_zero.2.1,
      c.recentered.at_zero.2.2⟩
  · exact ⟨c.recentered.cont.1,c.recentered.cont.2.1.congr hμ.symm,c.recentered.cont.2.2⟩
  · filter_upwards [hlocal hp,c.recentered.center] with g h h'
    exact h.fderiv_eq.trans h'
  · filter_upwards [hlocal h₀,c.recentered.bound] with g h h'
    unfold Center.D
    rw [h.fderiv_eq]
    exact h'

#print axioms germ
#print axioms same_center
end Extension


namespace Extension
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    (e : Extension a p C)

/-- One compact ball contains all the unscaled arguments, uniformly
for every perturbation in a common neighborhood. -/
theorem bounded {L : Set Model} (hL : IsCompact L) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ g in 𝓝 (nominal a p), ∀ z ∈ L, prep z ∈ e.U →
      ‖(StripGate.mixedInput C g (s^4) z,z.2)‖ ≤ r := by
  let J := fun g z => (Local.inverse (s^4) (replace e.read g z).1,z.2)
  have hR : Saddle.RegularAt (nominal a p) (replace e.read) :=
    (Saddle.RegularAt.const (keep_smooth.of_le (by simp))).add
      (e.regular.post (takeQ_smooth.of_le (by simp)))
  have hJ : Saddle.RegularAt (nominal a p) J :=
    (hR.post (g := fun x : Model => Local.inverse (s^4) x.1)
        (((smooth_inverse _).comp contDiff_fst).of_le (by simp))).pair
      (Saddle.RegularAt.const contDiff_snd)
  have hc : Continuous (J (nominal a p)) :=
    continuous_iff_continuousAt.mpr fun z => (hJ z).smooth.self_of_nhds.continuousAt
  obtain ⟨M,hM⟩ := hL.exists_bound_of_continuousOn hc.continuousOn
  have hu : ∀ᶠ g in 𝓝 (nominal a p), ∀ z ∈ L, ‖J g z‖ < |M| + 1 := by
    apply hL.eventually_forall_of_forall_eventually
    intro z hz
    have hh := (hM z hz).trans (le_abs_self M)
    exact (hJ z).value.norm.eventually (gt_mem_nhds (by
      change ‖J (nominal a p) z‖ < |M|+1
      linarith))
  refine ⟨|M|+1,by positivity,?_⟩
  filter_upwards [hu] with g hg z hz he
  have h := hg z hz
  simp only [J,replace,e.agrees g z he] at h
  exact h.le

theorem controls {L : Set Model} (hL : IsCompact L) :
    ∃ r : ℝ, 0 < r ∧ Center.Domain d (nominal a p) e.scalar (closedBall 0 r) ∧
    ∀ᶠ g in 𝓝 (nominal a p), ∀ z ∈ L, prep z ∈ e.U →
      let A := StripGate.mixedInput C g (s^4) z
      A ∈ closedBall 0 r ∧
      ‖e.scalar g A‖ ≤ ‖(C.read g z).1.2.2.2‖ + 2*‖z.2‖ := by
  obtain ⟨r,hr,hb⟩ := e.bounded hL
  refine ⟨r,hr,e.domain r hr,?_⟩
  filter_upwards [hb,e.solves,e.residual r] with g hg hs he z hz hu
  have h := hg z hz hu
  have ht := he _ _ h
  rw [e.full_switch hs.1 z hu] at ht
  refine ⟨?_,ht⟩
  rw [mem_closedBall,dist_zero_right]
  exact (le_max_left _ ‖z.2‖).trans h

#print axioms bounded
#print axioms controls
end Extension

section Integrated
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s) (C : Frame (nominal a p))

/-- The mixed inverse and Taylor expansion cover every actual switch
on periodic orbits through the marked region. The estimate only
involves the two actual strong tails, and uses the original center and
jet from an arbitrary local branch. -/
theorem switch_domain (hP : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g)))
    (c : Solution a p C) :
    ∃ (e : Extension a p C) (w : Center.Result d (nominal a p) e.scalar) (r : ℝ),
      0 < r ∧ Center.Domain d (nominal a p) e.scalar (closedBall 0 r) ∧
      w.shift = c.recentered.shift ∧ w.J = c.recentered.J ∧
      ∀ᶠ g in 𝓝 (nominal a p), w.μ g = c.recentered.μ g ∧
        ∀ x, SwitchArrow a p g x →
          ∃ z : Model, prep z = C.P g (recover false x) ∧
            C.read g z = C.Q g (recover true (g x)) ∧
            e.u g (C.replace g z) = z ∧
            let A := StripGate.mixedInput C g (s^4) z
            A ∈ closedBall 0 r ∧
            ‖e.scalar g A‖ ≤ ‖(C.read g z).1.2.2.2‖ + 2*‖z.2‖ := by
  obtain ⟨e,L,hL,h⟩ := covers a p C hP
  obtain ⟨w,hw,hJ,hμ⟩ := e.same_center c
  obtain ⟨r,hr,hD,he⟩ := e.controls hL
  refine ⟨e,w,r,hr,hD,hw,hJ,?_⟩
  filter_upwards [h,hμ,he] with g hg hm hv
  refine ⟨hm,?_⟩
  intro x hx
  obtain ⟨z,hz,hu,h₁,h₂,h₃,h₄⟩ := hg x hx
  exact ⟨z,h₁,h₃.symm.trans h₂,h₄,hv z hz hu⟩

#print axioms switch_domain
end Integrated

end Closing.StripDomain
