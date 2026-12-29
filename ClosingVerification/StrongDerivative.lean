module

public import ClosingVerification.MovingFrame

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Uniform derivative bounds for the two strong stable coordinates in
moving frames. P is read forward and Q backward. For Q the compact set
is the image under the nominal forward step of a compact source set. -/
noncomputable section
open Filter Topology Set
open scoped ContDiff Manifold
namespace Closing.Mixed.Frame
open Center Local Local.Escape Local.Escape.FilterData Global Angular

variable {f : Global.Diff} (C : Frame f)

def strongP (g : Global.Diff) (x : Model) : Y :=
  (C.P g (localMap false false g ((C.P g).symm x))).2

def strongQ (g : Global.Diff) (x : Model) : Y :=
  (C.Q g (localMap true true (reverseDiff g) ((C.Q g).symm x))).1.2.2.2

private theorem joint_reindex {x : Model} {F : Global.Diff → Model → Model}
    {v : Global.Diff → Global.Diff} (hv : Continuous v) (hj : Joint F (v f,x)) :
    Joint (fun g => F (v g)) (f,x) := by
  let u := fun z : Global.Diff × Model => (v z.1,z.2)
  have ht : ContinuousAt u (f,x) :=
    ((hv.comp continuous_fst).prodMk continuous_snd).continuousAt
  refine ⟨ht.eventually hj.smooth,?_,?_,?_⟩
  · exact ContinuousAt.comp (f := u) (g := fun z => F z.1 z.2) hj.value ht
  · exact ContinuousAt.comp (f := u) (g := fun z => fderiv ℝ (F z.1) z.2) hj.first ht
  · exact ContinuousAt.comp (f := u) (g := fun z => fderiv ℝ (fderiv ℝ (F z.1)) z.2)
      hj.second ht

theorem joint_strongP (hP : ∀ x, Joint (fun g x => C.P g x) (f,x))
    {x : Model} (h : f (chart false x) ∈ north) :
    Joint C.strongP (f,x) := by
  have hm : Joint (localMap false false) (f,(C.P f).symm x) := by
    rw [C.P_id]
    exact joint_chart false false x f h
  have hp := ((C.P_reg x).comp hm).comp (hP _)
  have proj (y : Model) : Joint (fun _ : Global.Diff => (Prod.snd : Model → Y)) (f,y) :=
    Joint.const contDiff_snd.contDiffAt
  exact hp.comp (proj _)

theorem joint_strongQ (hQ : ∀ x, Joint (fun g x => (C.Q g).symm x) (f,x))
    {x : Model} (h : reverseDiff f (chart true x) ∈ north) :
    Joint C.strongQ (f,x) := by
  have hm : Joint (fun g => localMap true true (reverseDiff g)) (f,(C.Q f).symm x) := by
    rw [C.Q_id]
    exact joint_reindex (F := localMap true true) reverse_cont
      (joint_chart true true x (reverseDiff f) h)
  have hq := ((hQ x).comp hm).comp (C.Q_reg _)
  have proj (y : Model) : Joint (fun _ : Global.Diff => fun z : Model => z.1.2.2.2) (f,y) :=
    Joint.const contDiff_fst.snd.snd.snd.contDiffAt
  exact hq.comp (proj _)

private theorem uniform_bound {F : Global.Diff → Model → Y} {L : Set Model}
    (hL : IsCompact L) {lam : ℝ}
    (h : ∀ x ∈ L, Joint F (f,x) ∧ ‖fderiv ℝ (F f) x‖ < lam) :
    ∀ᶠ g : Global.Diff in 𝓝 f, ∀ x ∈ L,
      DifferentiableAt ℝ (F g) x ∧ ‖fderiv ℝ (F g) x‖ ≤ lam := by
  let A := {z : Global.Diff × Model |
    DifferentiableAt ℝ (F z.1) z.2 ∧ ‖fderiv ℝ (F z.1) z.2‖ ≤ lam}
  have hi : {f} ×ˢ L ⊆ interior A := by
    rintro ⟨g,x⟩ ⟨hg,hx⟩
    change g = f at hg
    subst g
    obtain ⟨hj,hd⟩ := h x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hj.smooth,hj.first.norm.eventually (gt_mem_nhds hd)] with z hz hz'
    exact ⟨first_diff hz,le_of_lt hz'⟩
  obtain ⟨u,v,ho,_,hu,hv,hh⟩ := generalized_tube_lemma isCompact_singleton hL isOpen_interior hi
  filter_upwards [ho.mem_nhds (hu (mem_singleton f))] with g hg
  exact fun x hx => interior_subset (hh (show (g,x) ∈ u ×ˢ v from ⟨hg,hv hx⟩))

variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s) (C : Frame (nominal a p))

theorem nominal_strongP {x : Model} (hx : x ∈ inner (form a p) R 1) :
    nominal a p (chart false x) ∈ north ∧
    C.strongP (nominal a p) =ᶠ[𝓝 x] fun z => a.r.lam • Local.flip z.2 := by
  have h : (fun z => nominal a p (chart false z)) =ᶠ[𝓝 x]
      fun z => chart false ((form a p).step 1 z) :=
    (a.member p).local_step a.base 1 x hx
  constructor
  · have he : nominal a p (chart false x) = chart false ((form a p).step 1 x) :=
      h.self_of_nhds
    rw [he]
    exact chart_north _ _
  · filter_upwards [h] with z hz
    change nominal a p (chart false z) = chart false ((form a p).step 1 z) at hz
    simp only [strongP,C.P_id,Equiv.refl_symm,Equiv.refl_apply,localMap,Function.comp_apply,
      hz,recover_chart]
    rfl

theorem nominal_strongQ {x : Model} (hx : x ∈ inner (form a p) R 3) :
    let y := (form a p).step 3 x
    reverseDiff (nominal a p) (chart true y) ∈ north ∧
    C.strongQ (nominal a p) =ᶠ[𝓝 y] fun z => a.r.lam • z.1.2.2.2 := by
  intro y
  have hi : ((form a p).step 3).symm y ∈ inner (form a p) R 3 := by
    rw [show y = (form a p).step 3 x from rfl, Diffeomorph.symm_apply_apply]
    exact hx
  have h : (fun z => reverseDiff (nominal a p) (chart true z)) =ᶠ[𝓝 y]
      fun z => chart true (((form a p).step 3).symm z) := by
    filter_upwards [((form a p).step 3).symm.continuous.continuousAt
      ((inner_open _ _ _).mem_nhds hi)] with z hz
    apply (nominal a p).homeo.injective
    change (nominal a p).homeo ((nominal a p).homeo.symm (chart true z)) =
      nominal a p (chart true (((form a p).step 3).symm z))
    rw [Homeomorph.apply_symm_apply]
    have hf : nominal a p (chart true (((form a p).step 3).symm z)) =
        chart true ((form a p).step 3 (((form a p).step 3).symm z)) :=
      ((a.member p).local_step a.base 3 _ hz).self_of_nhds
    rw [hf,Diffeomorph.apply_symm_apply]
  constructor
  · have he : reverseDiff (nominal a p) (chart true y) =
        chart true (((form a p).step 3).symm y) := h.self_of_nhds
    rw [he]
    exact chart_north _ _
  · filter_upwards [h] with z hz
    change reverseDiff (nominal a p) (chart true z) =
      chart true (((form a p).step 3).symm z) at hz
    simp only [strongQ,C.Q_id,Equiv.refl_symm,Equiv.refl_apply,localMap,Function.comp_apply,
      hz,recover_chart]
    rfl

private theorem flip_sub (x y : Y) :
    Local.flip x - Local.flip y = Local.flip (x-y) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [Local.flip,sub_eq_add_neg,add_comm]
  | succ i => simp [Local.flip,tail]

/-- A common neighborhood for both strong derivatives. The only frame
assumptions beyond those used at the switch are joint regularity of the
other two directions of the coordinate changes. -/
theorem strong_derivative {L U : Set Model} (hL : IsCompact L) (hU : IsCompact U)
    (hiL : L ⊆ inner (form a p) R 1) (hiU : U ⊆ inner (form a p) R 3)
    (hP : ∀ x, Joint (fun g x => C.P g x) (nominal a p,x))
    (hQ : ∀ x, Joint (fun g x => (C.Q g).symm x) (nominal a p,x))
    {lam : ℝ} (hlam : a.r.lam < lam) :
    ∀ᶠ g : Global.Diff in 𝓝 (nominal a p),
      (∀ x ∈ L, DifferentiableAt ℝ (C.strongP g) x ∧ ‖fderiv ℝ (C.strongP g) x‖ ≤ lam) ∧
      (∀ x ∈ (form a p).step 3 '' U,
        DifferentiableAt ℝ (C.strongQ g) x ∧ ‖fderiv ℝ (C.strongQ g) x‖ ≤ lam) := by
  refine (uniform_bound (F := C.strongP) hL ?_).and
    (uniform_bound (F := C.strongQ) (hU.image ((form a p).step 3).continuous) ?_)
  · intro x hx
    obtain ⟨hn,he⟩ := nominal_strongP a p C (hiL hx)
    refine ⟨C.joint_strongP hP hn,lt_of_le_of_lt ?_ hlam⟩
    rw [he.fderiv_eq]
    apply norm_fderiv_le_of_lip' ℝ a.r.hl.le
    filter_upwards with z
    rw [← smul_sub,flip_sub,norm_smul,Real.norm_eq_abs,abs_of_pos a.r.hl,flip_norm]
    exact mul_le_mul_of_nonneg_left (norm_snd_le (z-x)) a.r.hl.le
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hn,he⟩ := nominal_strongQ a p C (hiU hx)
    refine ⟨C.joint_strongQ hQ hn,lt_of_le_of_lt ?_ hlam⟩
    rw [he.fderiv_eq]
    apply norm_fderiv_le_of_lip' ℝ a.r.hl.le
    filter_upwards with z
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos a.r.hl]
    let t := z - (form a p).step 3 x
    exact mul_le_mul_of_nonneg_left ((norm_snd_le t.1.2.2).trans ((norm_snd_le t.1.2).trans
      ((norm_snd_le t.1).trans (norm_fst_le t)))) a.r.hl.le

#print axioms strong_derivative
end Closing.Mixed.Frame
