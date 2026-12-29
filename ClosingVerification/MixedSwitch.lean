module

public import ClosingVerification.CenterJoint
public import ClosingVerification.CenterSeed
public import ClosingVerification.FiberInterior

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Mixed switch coordinates. Replace the free P-clock and first fast
coordinate by the *actual* Q-clock and weak output, retaining the
P-stable data. The nominal replacement is the identity in these variables. -/
noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace Closing.Center

theorem joint_add {P E F : Type} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : P × E} {f g : P → E → F} (hf : Joint f b) (hg : Joint g b) :
    Joint (fun q x => f q x + g q x) b := by
  refine ⟨?_,hf.value.add hg.value,?_,?_⟩
  · filter_upwards [hf.smooth,hg.smooth] with z h k using h.add k
  · apply (hf.first.add hg.first).congr
    filter_upwards [hf.smooth,hg.smooth] with z h k
    exact (((first_diff h).hasFDerivAt.add (first_diff k).hasFDerivAt).fderiv).symm
  · apply (hf.second.add hg.second).congr
    filter_upwards [hf.smooth,hg.smooth] with z h k
    have he : fderiv ℝ (fun x => f z.1 x + g z.1 x) =ᶠ[𝓝 z.2]
        fun x => fderiv ℝ (f z.1) x + fderiv ℝ (g z.1) x := by
      filter_upwards [h.eventually (by decide),k.eventually (by decide)] with x a c
      exact ((first_diff a).hasFDerivAt.add (first_diff c).hasFDerivAt).fderiv
    exact (he.fderiv_eq.trans ((second_diff h).hasFDerivAt.add (second_diff k).hasFDerivAt).fderiv).symm

end Closing.Center
namespace Closing.Mixed
open Center Local Local.Escape Local.Escape.FilterData Global Angular

def prep (x : Model) : Model :=
  ((x.1.1,Local.flip x.1.2.1 + (16:ℝ) • e,x.1.2.2),x.2)

def keep (x : Model) : Model :=
  ((x.1.1,0,x.1.2.2.1,cons 0 (tail x.1.2.2.2)),x.2)

def takeQ (y : Model) : Model :=
  ((0,y.1.2.1,0,cons y.1.2.2.1 0),0)

def read (g : Global.Diff) (x : Model) := recover true (g (chart false (prep x)))
def replace (g : Global.Diff) (x : Model) := keep x + takeQ (read g x)

theorem prep_smooth : ContDiff ℝ ∞ prep :=
  (contDiff_fst.fst.prodMk (((smooth_flip.comp contDiff_fst.snd.fst).add contDiff_const).prodMk
    contDiff_fst.snd.snd)).prodMk contDiff_snd

theorem keep_smooth : ContDiff ℝ ∞ keep :=
  (contDiff_fst.fst.prodMk (contDiff_const.prodMk (contDiff_fst.snd.snd.fst.prodMk
    (smooth_cons contDiff_const (smooth_tail contDiff_fst.snd.snd.snd))))).prodMk contDiff_snd

theorem takeQ_smooth : ContDiff ℝ ∞ takeQ :=
  (contDiff_const.prodMk (contDiff_fst.snd.fst.prodMk (contDiff_const.prodMk
    (smooth_cons contDiff_fst.snd.snd.fst contDiff_const)))).prodMk contDiff_const

theorem pack_eq (x y : Model) :
    keep x + takeQ y =
      ((x.1.1,y.1.2.1,x.1.2.2.1,cons y.1.2.2.1 (tail x.1.2.2.2)),x.2) := by
  simp only [keep,takeQ,Prod.mk_add_mk,add_zero,zero_add]
  have he : cons (n := 11) 0 (tail x.1.2.2.2) + cons y.1.2.2.1 0 =
      cons y.1.2.2.1 (tail x.1.2.2.2) := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp
  rw [he]

theorem step_eq (s : Formulas) (x : Model) :
    s.step 2 (prep x) =
      ((-6-x.1.1,x.1.2.1,x.1.2.2.2 0,Gph s.B s.r x.1 - x.2),
        cons x.1.2.2.1 (tail x.1.2.2.2)) := by
  change switch (Gph s.B s.r) (prep x) = _
  simp [switch,prep]

theorem replace_eq (s : Formulas) (x : Model) :
    keep x + takeQ (s.step 2 (prep x)) = x := by
  rw [pack_eq,step_eq]
  simp

theorem zero_inner (s : Formulas) {R : ℝ} (h : 0 < R) : prep 0 ∈ inner s R 2 := by
  constructor
  · apply Fold.tube_open (I := Speed.P)
    · change (2:ℝ)-0 ∈ interior (Icc (0:ℝ) 3)
      rw [interior_Icc]
      norm_num
    · change |(32:ℝ)⁻¹ * (-(-0 + 16*1))| < 1
      norm_num
    · change |(32:ℝ)⁻¹ * (0 + 16*0)| < 1
      norm_num
  · refine ⟨?_,?_⟩
    · rw [step_eq]
      apply Fold.tube_open (I := Speed.Q)
      · change (-6:ℝ)-0+14 ∈ interior (Icc (4:ℝ) 16)
        rw [interior_Icc]
        norm_num
      · change |(2:ℝ)⁻¹ * 0| < 1
        norm_num
      · change |(2:ℝ)⁻¹ * 0| < 1
        norm_num
    · change ‖(0 : (ℝ × Y) × Y)‖ < R
      rwa [norm_zero]

variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s)

abbrev nominal := (a.member p).stage.map
abbrev form := Fold.model d a.r a.scale p

theorem near_step :
    read (nominal a p) =ᶠ[𝓝 0] fun x => (form a p).step 2 (prep x) := by
  have hz := zero_inner (form a p) (zero_lt_one.trans_le a.radius)
  filter_upwards [prep_smooth.continuous.continuousAt ((inner_open _ _ _).mem_nhds hz)] with x hx
  have h := ((a.member p).local_step a.base 2 (prep x) hx).self_of_nhds
  change nominal a p (chart false (prep x)) = chart true _ at h
  rw [read,h,recover_chart]

theorem near_id : replace (nominal a p) =ᶠ[𝓝 0] id := by
  filter_upwards [near_step a p] with x hx
  rw [replace,hx,replace_eq,id]
#print axioms near_id
end Closing.Mixed
