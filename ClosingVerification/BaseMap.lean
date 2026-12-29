module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import ClosingVerification.BaseProfile
public import ClosingVerification.BaseSpeedSchedule
public import ClosingVerification.BaseExtension

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Assemble the inverse on ℝ³ and restrict its support. -/
noncomputable section
open scoped ContDiff Manifold
open Filter Topology Set Real
namespace Closing.Fold
open Local Speed
variable {r : Rates}

def xy (a : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (cos a*u.1+sin a*u.2,cos a*u.2-sin a*u.1)
theorem xy_neg (a : ℝ) (u : ℝ × ℝ) : xy (-a) (xy a u) = u := by
  simp only [xy,cos_neg,sin_neg]
  refine Prod.ext ?_ ?_
  · dsimp only; linear_combination u.1 * sin_sq_add_cos_sq a
  · dsimp only; linear_combination u.2 * sin_sq_add_cos_sq a

def twisting : Motion := by
  refine Motion.mkPath
    (fun t x => (x.1,xy (t*angle x.1) x.2))
    (fun t x => (x.1,xy (-(t*angle x.1)) x.2))
    (by intro t x; simp only [xy_neg,Prod.mk.eta]) ?_ ?_ ?_ ?_
  · intro t x
    exact Prod.ext rfl (by simpa only [neg_neg] using xy_neg (-(t*angle x.1)) x.2)
  · unfold xy; fun_prop
  · unfold xy; fun_prop
  · intro x; simp [xy]

def shrinking (h : Small r) : Motion := by
  have hn (x : ℝ) : radius r x ≠ 0 := (radius_mem h x).1.ne'
  refine Motion.mkPath
    (fun t x => (x.1,exp (t * log (radius r x.1)) • x.2))
    (fun t x => (x.1,exp (-(t * log (radius r x.1))) • x.2))
    ?_ ?_ ?_ ?_ ?_
  · intro t x; simp [exp_neg,inv_smul_smul₀]
  · intro t x; simp [exp_neg,smul_inv_smul₀]
  · fun_prop (disch := intro p; exact hn _)
  · fun_prop (disch := intro p; exact hn _)
  · intro x; simp

variable {F : ℝ → ℝ ≃ₘ[ℝ] ℝ}

def across (q : SchedulePath r.b r.σ F) : Motion where
  f t := ⟨⟨fun x => (F t x.1,x.2),fun x => ((F t).symm x.1,x.2),
    by intro x; simp,by intro x; simp⟩,
    contMDiff_iff_contDiff.mpr (((F t).contDiff.comp contDiff_fst).prodMk contDiff_snd),
    contMDiff_iff_contDiff.mpr (((F t).symm.contDiff.comp contDiff_fst).prodMk contDiff_snd)⟩
  smooth := (q.1.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
    (contDiff_snd.comp contDiff_snd)
  start x := Prod.ext (q.2.1 _) rfl

def path (h : Small r) (q : SchedulePath r.b r.σ F) :=
  ((twisting.next (shrinking h)).next (across q)).next folding

def mapping (r : Rates) (f : ℝ → ℝ) (p : X) : X :=
  (out (f p.1) (v r p.1 p.2.1 p.2.2),
    height (f p.1) (v r p.1 p.2.1 p.2.2),z r p.1 p.2.1 p.2.2)

theorem endpoint (h : Small r) (q : SchedulePath r.b r.σ F) (x : X) :
    (path h q).f 1 x = mapping r (F 1) x := by
  change folding.f 1 (F 1 x.1,exp (1 * log (radius r x.1)) • xy (1*angle x.1) x.2) = _
  rw [one_mul,one_mul,exp_log (radius_mem h _).1]
  exact folding_end (F 1 x.1) (v r x.1 x.2.1 x.2.2) (z r x.1 x.2.1 x.2.2)

def unpack3 (p : Base) : X := (p 0,p 1,p 2)
def pack3 (x : X) : Base := WithLp.toLp 2 ![x.1,x.2.1,x.2.2]

@[simp] theorem unpack_pack (x : X) : unpack3 (pack3 x) = x := rfl
@[simp] theorem pack_unpack (x : Base) : pack3 (unpack3 x) = x := by
  ext i
  fin_cases i <;> rfl

@[fun_prop] theorem unpack_smooth : ContDiff ℝ ∞ unpack3 := by unfold unpack3; fun_prop
@[fun_prop] theorem pack_smooth : ContDiff ℝ ∞ pack3 := by
  suffices hv : ContDiff ℝ ∞ (fun x => (pack3 x).ofLp) from
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hv
  unfold pack3
  dsimp only
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp <;> fun_prop

def xyz : Base ≃ₘ[ℝ] X :=
  ⟨⟨unpack3,pack3,pack_unpack,unpack_pack⟩,contMDiff_iff_contDiff.mpr unpack_smooth,
    contMDiff_iff_contDiff.mpr pack_smooth⟩

def transport (P : Motion) (t : ℝ) : Base ≃ₘ[ℝ] Base := (xyz.trans (P.f t)).trans xyz.symm
theorem transport_apply (P : Motion) (t : ℝ) (x : Base) :
    transport P t x = pack3 (P.f t (unpack3 x)) := rfl
theorem transport_smooth (P : Motion) : ContDiff ℝ ∞ (fun z : ℝ × Base => transport P z.1 z.2) := by
  simp only [transport_apply]
  exact pack_smooth.comp (P.smooth.comp (contDiff_fst.prodMk (unpack_smooth.comp contDiff_snd)))
theorem transport_start (P : Motion) (x : Base) : transport P 0 x = x := by
  rw [transport_apply,P.start,pack_unpack]

theorem build (h : Small r) {K : Set Base} (hk : IsCompact K) :
    ∃ (H : Base ≃ₘ[ℝ] Base) (f : ℝ → ℝ), BaseSupport H ∧ Schedule r.b r.σ f ∧
      ∀ p ∈ K, H p = pack3 (mapping r f (unpack3 p)) := by
  obtain ⟨F,hF⟩ := schedule r.hb h.b r.hσ h.σ
  let P := path h hF
  obtain ⟨H,hH,hw⟩ := BaseExtension.extend (transport P) (transport_smooth P) (transport_start P) hk
  refine ⟨H,F 1,hH,hF.2.2,?_⟩
  intro p hp
  rw [hw _ hp,transport_apply]
  exact congrArg pack3 (endpoint h hF (unpack3 p))

#print axioms build
end Closing.Fold

