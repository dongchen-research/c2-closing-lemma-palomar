module

public import ClosingVerification.ScaledGate
public import ClosingVerification.LocalEstimates
public import ClosingVerification.PolarBase

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! From the residual of the twelve actual equations to errors
in the two physical scalar readings of a low visit. -/
noncomputable section
namespace Closing.Gate
open Angular Local
open DigitsReal (digit width)

def raw (x : ℝ × V) : ℝ × ℝ :=
  (1-(physical x.1 x.2).2.2.1, (physical x.1 x.2).2.2.2 0)

def read (r : ℝ) (p : Concrete.V) := raw (r,Sample.inputs p)

theorem raw_smooth : ContDiff ℝ 1 raw := by
  unfold raw
  simp only [physical,cons_head,X₀,X₁,Y₀,Y₁,Quadrics.M₁,Quadrics.M₂]
  fun_prop

theorem read_smooth : ContDiff ℝ 1 (fun x : ℝ × Concrete.V => read x.1 x.2) := by
  exact raw_smooth.comp (contDiff_fst.prodMk (Sample.inputs.contDiff.comp contDiff_snd))

def model (r : ℝ) (d : Fin 3) (e : Fin 4) (a : Oval.Plane) : ℝ × ℝ :=
  ((1-r)*(digit d.castSucc+r*(width d.castSucc*(digit e+a.1))),
   (1-r)*(digit d.succ+r*(width d.succ*(digit e+a.1)+a.2)))

set_option maxHeartbeats 800000 in
theorem reading_bound {Δ τ ρ R : ℝ} {B : Sample.Polar} {E : Sample.OutputEquiv}
    (hg : Geometric Δ τ ρ (Sample.inCoordinates B E)) (hR : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℝ) (p : Concrete.V) (z : Direction) (η : ℝ),
      0 ≤ r → r ≤ 1/2 → ‖p‖ ≤ R → |p.1-1| ≤ η →
      ‖p.2.1 - (WithLp.toLp 2 z.val : Concrete.Z)‖ ≤ η →
      ‖Sample.inCoordinates B E p‖ ≤ η → C * η < 1 →
      ∃ d e, ∃ y ∈ Oval.component τ (d,e),
        ‖read r p - model r d e y‖ ≤ C * η := by
  obtain ⟨A,hA,ha⟩ := close_to_oval hg (Sample.smooth_quad B E) hR
  obtain ⟨L,hl⟩ := read_smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:ℝ × Concrete.V) (R+1)) (isCompact_closedBall _ _)
  let C : ℝ := (L+1:ℝ)*A
  have hac : A ≤ C := le_mul_of_one_le_left (by linarith) (by simp)
  refine ⟨C,hA.trans hac,?_⟩
  intro r p z η hr hr' hp hy hz hg' he
  have hη : 0 ≤ η := (norm_nonneg _).trans hg'
  have ht := (mul_le_mul_of_nonneg_right hac hη).trans_lt he
  obtain ⟨⟨d,e⟩,y,hmem,hd⟩ := ha p _ η hp (Sample.unit z) hy hz hg' ht
  let q : Concrete.V := (1,WithLp.toLp 2 z.val, Geometry.param τ ρ
    (WithLp.toLp 2 z.val) (d,e) y)
  change ‖p - q‖ ≤ A * η at hd
  have hq : ‖q‖ ≤ R+1 := by
    have h := norm_sub_le p (p-q)
    rw [sub_sub_cancel] at h
    linarith
  have hball (x : Concrete.V) (h : ‖x‖ ≤ R+1) : (r,x) ∈ Metric.closedBall (0:ℝ × Concrete.V) (R+1) := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hr]
    exact max_le (by linarith) h
  have hb := hl.dist_le_mul _ (hball p (by linarith)) _ (hball q hq)
  rw [dist_eq_norm,Prod.dist_eq] at hb
  simp only [dist_self,dist_eq_norm,max_eq_right (norm_nonneg _)] at hb
  have hh : read r q = model r d e y := by
    have ht' := physical_oval hr' hg d e z y hmem
    exact Prod.ext ht'.2.1 ht'.2.2
  refine ⟨d,e,y,hmem,?_⟩
  rw [← hh]
  apply hb.trans
  exact (mul_le_mul_of_nonneg_left hd L.coe_nonneg).trans (by
    unfold C
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hη))

#print axioms reading_bound
end Closing.Gate

