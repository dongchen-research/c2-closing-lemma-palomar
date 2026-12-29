module

public import ClosingVerification.PerturbRowsSlope

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Construct the new perturbed state, identify its value on all
attained chains, and propagate the bounds needed to repeat. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox DigitsReal Nominal.Rows
set_option maxHeartbeats 1600000
variable {r s τ C H B p q t η ε K M a μ v L : ℝ} {i : Fin 3} {j k : Fin 4}
  {f : Perturb.Arcs} {g : CellsAt} {X : State} {z : Ends}

def rows (X : State) (r τ : ℝ) (g : CellsAt) (j : Fin 4) : Cells where
  link := bset r
  cell := fun i => {w | Branch r τ i j w}
  F := fun _ => X.F
  L := fun _ => X.L
  R := fun _ => X.R
  C := g j

def oldL (X : State) (r τ q t : ℝ) (g : CellsAt) (j : Fin 4) :=
  X.L ∘ child (rows X r τ g j) q t 0
def oldR (X : State) (r τ q t : ℝ) (g : CellsAt) (j : Fin 4) :=
  X.R ∘ child (rows X r τ g j) q t 3

def advance (X : State) (r τ p q t a v : ℝ) (g : CellsAt) : State where
  F := glue r fun j => (rows X r τ g j).scaled p q t
  L := glue r fun j => recenter r a j (oldL X r τ q t g j)
  R := glue r fun j => recenter r a j (oldR X r τ q t g j)
  DL := fun j => X.DL 0 + v • oldL X r τ q t g j (base r j)
  DR := fun j => X.DR 3 + v • oldR X r τ q t g j (base r j)

/-- L bounds the derivative of the displacement. The sharper value
bound enters only at levels where a new row is actually made. -/
structure OldBounds (X : State) (r η K L : ℝ) : Prop where
  control : ∀ j, Control X.F X.L X.R r η K j
  slope : ∀ j, Matched.Trace X.F r L j

def scalar (X : State) := slice X.F 0

structure Step (X : State) (r s τ p q t a η ε K M C H B μ L : ℝ)
    (g : CellsAt) (f : Perturb.Arcs) : Prop where
  cfg : Config r p q t η ε K M
  region : Region s r q τ C H B M
  stable : 6*q ≤ a
  old : OldBounds X r η K L
  estimate : ∀ i j, Estimate r τ ε f i j (g j i)
  low : Low s τ C H B f
  improved : Window.SmallLinks (C*s) (StripOrbit.displacement r (scalar X))
  centerProduct : |Perturb.product (rows X r τ g 0) r 4-1| ≤ μ
  mpos : 0 < μ
  msmall : 6001*μ ≤ L
  lsmall : L ≤ 1/10
  start : |q/r-1| ≤ μ
  finish : |r/p-1| ≤ μ
  arc : B*s^3 ≤ μ
  loss : 2*K*r^3 ≤ μ
  transfer : (64*ε+81*η)/p ≤ μ*r/2

namespace Step
variable (h : Step X r s τ p q t a η ε K M C H B μ L g f)
include h

theorem source (j : Fin 4) : Source (rows X r τ g j) r p q t η ε K M s τ C H B f j :=
  ⟨h.cfg,h.region,h.old.control,fun _ => rfl,fun _ => rfl,fun i => h.estimate i j,
    h.low,h.improved⟩

theorem slope (j : Fin 4) : Slope (rows X r τ g j) r s p q B K μ := by
  refine ⟨h.mpos,by linarith [h.msmall,h.lsmall],?_,?_,h.start,h.finish,h.arc,h.loss⟩
  · intro k x hx
    exact (h.old.slope k x hx).trans h.lsmall
  · have hu := h.centerProduct
    norm_num [product,weight,LinkRound.Data.scalar,rows] at hu ⊢
    exact hu

theorem old_bounds (v : ℝ) : OldBounds (advance X r τ p q t a v g) r η K L := by
  constructor
  · intro j
    let F := fun k => (rows X r τ g k).scaled p q t
    let J := fun k => recenter r a k (oldL X r τ q t g k)
    let R := fun k => recenter r a k (oldR X r τ q t g k)
    refine glue_control (F := F) (L := J) (R := R) h.cfg.pos h.cfg.narrow
      ((h.source j).matched.propagate h.stable ?_)
    intro x hx
    exact ((h.source j).fresh_slope (h.slope j) h.transfer x hx).trans
      (h.msmall.trans h.lsmall)
  · intro j x hx
    have hz : (x,0,0) ∈ bset r j := ⟨hx,by simp⟩
    have hh := glue_local h.cfg.pos h.cfg.narrow hz fun k => (rows X r τ g k).scaled p q t
    have he : scalar (advance X r τ p q t a v g) =ᶠ[𝓝 x] slice ((rows X r τ g j).scaled p q t) 0 :=
      (show ContinuousAt (fun y : ℝ => ((y,0,0):Ends)) x by fun_prop).tendsto.eventually hh
    change |deriv (scalar (advance X r τ p q t a v g)) x-1| ≤ L
    rw [he.deriv_eq]
    exact ((h.source j).fresh_slope (h.slope j) h.transfer x hx).trans h.msmall

theorem comparison (v : ℝ) (hz : z ∈ bset r j) :
    |(advance X r τ p q t a v g).F z-predicted (rows X r τ g j) r p q f j z.1| ≤
      (64*ε+81*η)/p := by
  dsimp only [advance]
  rw [(glue_local h.cfg.pos h.cfg.narrow hz _).eq_of_nhds]
  exact ((h.source j).solve hz).2.2

private theorem decode {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (v : ℝ) (x z y w : W) :
    x + (z+v • w) + (v*a) • (a⁻¹ • (y-w)) = x+z+v • y := by
  have ha : 0 < a := by linarith [h.cfg.qpos,h.stable]
  rw [smul_smul,mul_assoc,mul_inv_cancel₀ ha.ne',mul_one,smul_sub]
  abel

/-- The actual unknowns can be identified with the constructed solution
anywhere in the full admissible domain, including for the two stable ends. -/
theorem identify (v : ℝ) (hz : z ∈ bset r j) {w : Internal}
    (hw : (rows X r τ g j).Solves (endData q t z) w) :
    let U := advance X r τ p q t a v g
    let y := arg (endData q t z) w 0
    let y' := arg (endData q t z) w 3
    U.F z = 1-(1-X.F y')/p ∧
    U.DL j + (v*a) • U.L z = X.DL 0 + v • X.L y ∧
    U.DR j + (v*a) • U.R z = X.DR 3 + v • X.R y' := by
  have hsol := (h.source j).bounds.solution_eq hw
  rw [← hsol]
  dsimp only [advance]
  rw [(glue_local h.cfg.pos h.cfg.narrow hz _).eq_of_nhds,
    (glue_local h.cfg.pos h.cfg.narrow hz _).eq_of_nhds,
    (glue_local h.cfg.pos h.cfg.narrow hz _).eq_of_nhds]
  have hL := h.decode v (0 : Right) (X.DL 0) (oldL X r τ q t g j z)
    (oldL X r τ q t g j (base r j))
  have hR := h.decode v (0 : Left) (X.DR 3) (oldR X r τ q t g j z)
    (oldR X r τ q t g j (base r j))
  simp only [zero_add] at hL hR
  exact ⟨rfl,hL,hR⟩

theorem drift (hv : 0 ≤ v) (j : Fin 4) :
    let U := advance X r τ p q t a v g
    ‖U.DL j‖ ≤ ‖X.DL 0‖ + v ∧ ‖U.DR j‖ ≤ ‖X.DR 3‖ + v := by
  have hx := box_base h.cfg.pos j
  have hs := h.source j
  have hl : ‖oldL X r τ q t g j (base r j)‖ ≤ 1 :=
    (hs.stable 0 (hs.matched.child_mem hx 0)).1
  have hu : ‖oldR X r τ q t g j (base r j)‖ ≤ 1 :=
    (hs.stable 3 (hs.matched.child_mem hx 3)).2
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hv]
    exact add_le_add le_rfl (mul_le_of_le_one_right hv hl)
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hv]
    exact add_le_add le_rfl (mul_le_of_le_one_right hv hu)
end Step

namespace OldBounds
variable (h : OldBounds X r η K L)
include h

theorem end_error (hη : 0 ≤ η) (hz : z ∈ bset r j) :
    |X.F z-scalar X z.1| ≤ η := by
  rw [← Real.dist_eq]
  exact (h.control j).sensitive.fast hη hz

theorem derivative (hr : 0 < r) (j : Fin 4) (w : ℝ) (hw : |w| ≤ 21/10) :
    let D := StripOrbit.displacement r (scalar X) j
    DifferentiableAt ℝ D w ∧ |deriv D w| ≤ L := by
  let y := Tuning.chart r j w
  have hv := mul_pos hr (DigitsReal.width_pos j)
  have he : |y-Tuning.center r j| ≤ RoundBox.radius r j := by
    unfold y
    rw [Tuning.chart,add_sub_cancel_left,abs_mul,abs_of_pos hv]
    exact mul_le_mul_of_nonneg_left hw hv.le
  have hx : (y,0,0) ∈ bset r j := ⟨he,by simp⟩
  have hh : DifferentiableAt ℝ (scalar X) y :=
    (slice_deriv ((h.control j).smooth _ hx).1).differentiableAt
  have hd := Tuning.chart_deriv r j w
  have hc := ((hh.hasDerivAt.comp w hd).sub hd).div_const (r*width j)
  have hval : (deriv (scalar X) y*(r*width j)-r*width j)/(r*width j) =
      deriv (scalar X) y-1 := by apply (div_eq_iff hv.ne').mpr;ring
  rw [hval] at hc
  let D := StripOrbit.displacement r (scalar X) j
  have hd' : HasDerivAt D (deriv (scalar X) y-1) w := hc
  exact ⟨hd'.differentiableAt,by rw [hd'.deriv];exact h.slope j y he⟩

theorem endData {Δ : ℝ} (hr : 0 < r) (hl : L ≤ Δ/5) (he : η ≤ Δ/2*r)
    (hη : 0 ≤ η)
    (hobs : ∀ e, ∃ (x : Ends) (y z : ℝ) (i j : Fin 4), x ∈ bset r e ∧
      x.1 = StripOrbit.cell r e z ∧ X.F x = StripOrbit.cell r e y ∧
      |y - digit i| ≤ 2*Δ ∧ |z - digit j| ≤ 2*Δ ∧ |z| ≤ 21/10) :
    StripStep.EndData Δ (StripOrbit.displacement r (scalar X)) := by
  constructor
  · intro e
    obtain ⟨x,y,z,i,j,hx,hz,hy,hyi,hzj,hz'⟩ := hobs e
    have hv := h.end_error hη hx
    rw [hz,hy,← StripOrbit.cell_displacement hr (scalar X) e z] at hv
    let D := StripOrbit.displacement r (scalar X) e z
    have hh : r*width e*|y-z-D| ≤ η := by
      rw [← abs_of_pos (mul_pos hr (DigitsReal.width_pos e)),← abs_mul]
      exact le_trans (le_of_eq (congrArg (fun t : ℝ => |t|) (by
        show r*width e*(y-z-D) = StripOrbit.cell r e y - StripOrbit.cell r e (z+D)
        unfold StripOrbit.cell;ring))) hv
    refine ⟨y,z,i,j,hyi,hzj,hz',?_⟩
    apply le_of_mul_le_mul_left _ hr
    exact (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hr.le (Tuning.width_bounds e).1) (abs_nonneg _)).trans
      (hh.trans (he.trans_eq (by ring)))
  · intro e t ht
    have hh := h.derivative hr e t ht
    exact ⟨hh.1,hh.2.trans hl⟩
end OldBounds

#print axioms Step.old_bounds
#print axioms Step.identify
#print axioms Step.drift
#print axioms OldBounds.endData
end Closing.Fold.Perturb

