module

public import ClosingVerification.PerturbImplicitInverse
public import ClosingVerification.PerturbImplicitScaled

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Pack the observed scalar and the quadratic system into the original
lifted coordinates. The auxiliary assignment is a separate block. -/
noncomputable section
open Filter Set Topology
namespace Closing.PerturbImplicit
open Angular Fold.Nominal PerturbArc LinkRound
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 100000
variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {s t C : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def pack : (ℝ × ℝ × Clock × Y) →L[ℝ] Angular.V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => (q.2.1,q.2.2.1,Local.cons q.1 q.2.2.2)
      map_add' := by
        intro p q
        refine Prod.ext rfl (Prod.ext rfl ?_)
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => simp [Local.cons_succ]
      map_smul' := by
        intro r q
        refine Prod.ext rfl (Prod.ext rfl ?_)
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => simp [Local.cons_succ] }

theorem dominates (q : ℝ × ℝ × Clock × Y) : ‖q‖ ≤ ‖pack q‖ := by
  rcases q with ⟨y,h,z,v⟩
  have hy : ‖y‖ ≤ ‖Local.cons y v‖ := norm_le_pi_norm (Local.cons y v) 0
  have hv : ‖v‖ ≤ ‖Local.cons y v‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    simpa only [Local.cons_succ] using norm_le_pi_norm (Local.cons y v) i.succ
  change ‖(y,h,z,v)‖ ≤ ‖(h,z,Local.cons y v)‖
  simp only [Prod.norm_def]
  exact max_le (hy.trans (le_max_of_le_right (le_max_right _ _)))
    (max_le_max le_rfl (max_le_max le_rfl hv))

abbrev Joint (E F : Type) := E × Angular.V × F

def linearPart (d : Switch.Data Δ) (φ : Switch.Params) (s : ℝ) : Angular.V →L[ℝ] Angular.V :=
  let h := ContinuousLinearMap.fst ℝ ℝ (Clock × Angular.U)
  let z := (ContinuousLinearMap.fst ℝ Clock Angular.U).comp
    (ContinuousLinearMap.snd ℝ ℝ (Clock × Angular.U))
  pack.comp (((1-s^4) • (X+s^4 • Xone)).prod (h.prod (z.prod (s^9 • linear d φ.2.1))))

def embed : Y →L[ℝ] Angular.V :=
  pack.comp (ContinuousLinearMap.prod (0 : Y →L[ℝ] ℝ)
    (ContinuousLinearMap.prod (0 : Y →L[ℝ] ℝ)
      (ContinuousLinearMap.prod (0 : Y →L[ℝ] Clock) (ContinuousLinearMap.id ℝ Y))))

def derivative (d : Switch.Data Δ) (φ : Switch.Params) (s : ℝ) (q : Angular.V) :=
  linearPart d φ s + embed.comp (d.system.polarCLM q)

theorem derivative_apply (d : Switch.Data Δ) (φ : Switch.Params) (s : ℝ) (q v : Angular.V) :
    derivative d φ s q v = pack (measuredAt d q φ s v) := by
  change pack ((1-s^4)*(X v+s^4*Xone v),v.1,v.2.1,s^9 • d.ι φ.2.1 v) +
    pack (0,0,0,d.B q v) = _
  rw [← map_add]
  simp [measuredAt,add_comm]

variable (d : Switch.Data Δ) (φ : Switch.Params) (s : ℝ)
    (A : E →L[ℝ] Angular.V) (H : Angular.V →L[ℝ] F) (b : Angular.V)

def full (x : Joint E F) : Joint E F :=
  (x.1,(linearPart d φ s x.2.1 + embed (d.system.G x.2.1)) + A x.1 + b,
    x.2.2 - H x.2.1)

def jointInput : Joint E F →L[ℝ] E := ContinuousLinearMap.fst ℝ E (Angular.V × F)
def jointPoint : Joint E F →L[ℝ] Angular.V := (ContinuousLinearMap.fst ℝ Angular.V F).comp
  (ContinuousLinearMap.snd ℝ E (Angular.V × F))
def jointAux : Joint E F →L[ℝ] F := (ContinuousLinearMap.snd ℝ Angular.V F).comp
  (ContinuousLinearMap.snd ℝ E (Angular.V × F))

def fullD (x : Joint E F) : Joint E F →L[ℝ] Joint E F :=
  jointInput.prod (((derivative d φ s x.2.1).comp jointPoint + A.comp jointInput).prod
    (jointAux - H.comp jointPoint))

theorem full_smooth : ContDiff ℝ 2 (full d φ s A H b) := by
  have hg : ContDiff ℝ 2 d.system.G := by
    change ContDiff ℝ 2 (fun p => (2:ℝ)⁻¹ • d.system.polarCLM p p)
    fun_prop
  unfold full
  fun_prop

theorem full_derivative (x : Joint E F) :
    fderiv ℝ (full d φ s A H b) x = fullD d φ s A H x := by
  let π : Joint E F →L[ℝ] Angular.V := jointPoint
  let μ : Joint E F →L[ℝ] E := jointInput
  let ν : Joint E F →L[ℝ] F := jointAux
  have hg := (d.system.derivative d.symm (π x)).comp x π.hasFDerivAt
  have hq := ((linearPart d φ s).hasFDerivAt.comp x π.hasFDerivAt).add
    (embed.hasFDerivAt.comp x hg)
  have ht := (hq.add (A.hasFDerivAt.comp x μ.hasFDerivAt)).add_const b
  have hp := (show HasFDerivAt ν ν x from ν.hasFDerivAt).sub (H.hasFDerivAt.comp x π.hasFDerivAt)
  exact (μ.hasFDerivAt.prodMk (ht.prodMk hp)).fderiv

theorem fullD_apply (x v : Joint E F) :
    fullD d φ s A H x v = (v.1,pack (measuredAt d x.2.1 φ s v.2.1) + A v.1,
        v.2.2 - H v.2.1) := by
  rw [← derivative_apply]
  rfl

def linearHessian (x : Joint E F) : Joint E F →L[ℝ] Joint E F :=
  (0 : Joint E F →L[ℝ] E).prod
    (((embed.comp (d.system.polarCLM x.2.1)).comp jointPoint).prod
      (0 : Joint E F →L[ℝ] F))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def hessian : Joint E F →L[ℝ] Joint E F →L[ℝ] Joint E F :=
  LinearMap.toContinuousLinearMap
    { toFun := linearHessian d
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro v
        change (0,embed (d.B (x.2.1+y.2.1) v.2.1),0) =
          ((0,embed (d.B x.2.1 v.2.1),0) : Joint E F) + (0,embed (d.B y.2.1 v.2.1),0)
        simp
      map_smul' := by
        intro r x
        apply ContinuousLinearMap.ext
        intro v
        change (0,embed (d.B (r • x.2.1) v.2.1),0) =
          r • ((0,embed (d.B x.2.1 v.2.1),0) : Joint E F)
        simp }

theorem full_second (x : Joint E F) :
    second (full d φ s A H b) x = hessian d := by
  have hd : fderiv ℝ (full d φ s A H b) = fun y : Joint E F =>
      fullD d φ s A H 0 + hessian d y := by
    funext y
    rw [full_derivative]
    apply ContinuousLinearMap.ext
    intro v
    change fullD d φ s A H y v = fullD d φ s A H 0 v +
      (0,embed (d.B y.2.1 v.2.1),0)
    rw [fullD_apply,fullD_apply]
    change (v.1,pack (measuredAt d y.2.1 φ s v.2.1) + A v.1,v.2.2 - H v.2.1) =
      (v.1,pack (measuredAt d 0 φ s v.2.1) + A v.1,v.2.2 - H v.2.1) +
      (0,pack (0,0,0,d.B y.2.1 v.2.1),0)
    simp only [Prod.mk_add_mk,add_zero,Prod.mk.injEq,true_and,and_true]
    rw [add_right_comm,← map_add]
    simp [measuredAt,add_comm]
  rw [second,hd]
  exact (((hessian d : Joint E F →L[ℝ] Joint E F →L[ℝ] Joint E F).hasFDerivAt).const_add
    (fullD d φ s A H 0)).fderiv

#print axioms full_smooth
#print axioms full_derivative
#print axioms full_second
end Closing.PerturbImplicit

