module

public import ClosingVerification.StripObservedSharp
public import ClosingVerification.PerturbRowsBoost
public import ClosingVerification.PerturbRowsRates

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! All analytic data for a perturbed step follow from the old bounds,
measurements of one passage of each type, and solved regular cells. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox DigitsReal Nominal.Rows CarryImprovement
set_option maxHeartbeats 1600000

variable {s τ p q t a A ρ Δ H B D P ν L : ℝ} {x : StripStep.Entry}
  {f : Perturb.Arcs} {g : CellsAt} {X : State}

def slopes (X : State) (s : ℝ) : V := fun j => deriv (scalar X) (Tuning.center (s^4) j) - 1

def disp (X : State) (s : ℝ) := StripOrbit.displacement (s^4) (scalar X)

def centers (X : State) (s : ℝ) := Window.centerD (disp X s)

theorem slope_product :
    slope (slopes X s) = product (rows X (s^4) τ g 0) (s^4) 4 - 1 := by
  have he (k : Fin 4) : weight (rows X (s^4) τ g 0) (s^4) k = 1 + slopes X s k := by
    change deriv (scalar X) (Tuning.center (s^4) k) = 1 + (deriv (scalar X) (Tuning.center (s^4) k) - 1)
    ring
  norm_num [product,he,CarryImprovement.slope]
  ring

theorem products {y : V} (h : ∀ i, |y i| ≤ L) (hl : L ≤ 1) :
    (∀ j, |weights y j-1| ≤ 7*L) ∧ |slope y| ≤ 15*L := by
  have hn := (abs_nonneg _).trans (h 3)
  have hh (i) (z c : ℝ) (hz : |z-1| ≤ c) : |z*(1+y i)-1| ≤ 2*c+L := by
    have hu : |1+y i| ≤ 2 := by
      linarith [abs_add_le 1 (y i),h i,show |(1:ℝ)| = 1 by norm_num]
    have hc := (abs_nonneg _).trans hz
    rw [show z*(1+y i)-1 = (z-1)*(1+y i)+y i by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith only [mul_le_mul hz hu (abs_nonneg _) hc,h i]
  have h₁ (i) : |1+y i-1| ≤ L := by simpa using h i
  have h₂ (i j) := hh j _ _ (h₁ i)
  have h₃ (i j k) := hh k _ _ (h₂ i j)
  have h₄ := hh 3 _ _ (h₃ 0 1 2)
  constructor
  · intro i
    fin_cases i
    · exact (h₃ 1 2 3).trans (by linarith)
    · exact (h₂ 2 3).trans (by linarith)
    · exact (h₁ 3).trans (by linarith)
  · exact h₄.trans (by linarith)

theorem OldBounds.move {η K : ℝ} (h : OldBounds X (s^4) η K L) (hs : 0 < s)
    (hL : 0 ≤ L) (i : Fin 4) (w : ℝ) (hw : |w| ≤ 21/10) :
    |disp X s i w - centers X s i| ≤ 3*L := by
  have hr := pow_pos hs 4
  have he := (convex_Icc (𝕜 := ℝ) (-(21/10):ℝ) (21/10)).norm_image_sub_le_of_norm_deriv_le
    (f := disp X s i) (fun u hu => (h.derivative hr i u (abs_le.mpr hu)).1)
    (fun u hu => (show ‖deriv (disp X s i) u‖ ≤ L by
      rw [Real.norm_eq_abs];exact (h.derivative hr i u (abs_le.mpr hu)).2))
    (show (0:ℝ) ∈ Icc (-(21/10):ℝ) (21/10) by norm_num) (abs_le.mp hw)
  rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs] at he
  exact he.trans (by linarith [mul_le_mul_of_nonneg_left hw hL])

def Observations (ν A s : ℝ) (x : StripStep.Entry) (X : State) :=
  Rough ν A s x (centers X s) (slopes X s)

abbrev Valid (X : State) (s D : ℝ) :=
  OldBounds X (s^4) (sensitivity s) (hessian s D) (bound s D)

structure Improved (X : State) (s A ρ : ℝ) (x : StripStep.Entry) : Prop where
  small : Window.SmallLinks (shiftBound A*s) (disp X s)
  slope : |CarryImprovement.slope (slopes X s)| ≤ slopeBound A ρ*s^4
  norm : ‖StripStep.normalized s x (centers X s)‖ ≤ 1200*roundConstant A

theorem Gain.control (h : Gain ν A ρ s) (ho : Valid X s D) (hd : D*s ≤ 1) (hD : 0 ≤ D)
    (r : Observations ν A s x X) (hx : Window.mass x ≤ 1) (ha : A ≤ P) (hp : 7*D ≤ P) :
    Improved X s A ρ x ∧ Nonempty (StripStep.Readings ν P s x (centers X s)) := by
  have hs := h.pos
  have hb := h.large
  have _ := hD
  have h₁ : bound s D ≤ s^2 := by
    unfold bound
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg s)]
  have h₂ : s^2 ≤ s := by nlinarith [h.one]
  have h₃ : 16*s^2 ≤ A*s^2 := mul_le_mul_of_nonneg_right hb (sq_nonneg s)
  have h₄ := h.small
  have hu (i : Fin 4) : |slopes X s i| ≤ bound s D :=
    ho.slope i _ (box_base (pow_pos hs 4) i).1
  obtain ⟨hw,hp'⟩ := products hu (h₁.trans (h₂.trans h.one))
  have hw' (i) := (hw i).trans (show 7*bound s D ≤ 1/2 by linarith [sq_nonneg s])
  have hu' := hp'.trans (show 15*bound s D ≤ A*s^2 by linarith [sq_nonneg s])
  obtain ⟨hh,hp'',hn⟩ := h.improve x _ _ r hx hw' hu'
  refine ⟨⟨?_,hp'',hn⟩,⟨Rough.readings r ha (fun i => (hw i).trans ?_) hu'⟩⟩
  · intro i w hw
    have hb' : 0 ≤ bound s D := (abs_nonneg _).trans (hu 0)
    have hm := ho.move hs hb' i w hw
    have hc := (constants (show 1 ≤ A by linarith)).2
    have hv := mul_le_mul_of_nonneg_right (show 1 ≤ roundConstant A by linarith) hs.le
    change |disp X s i w| ≤ _
    unfold shiftBound
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (hh i),abs_le.mp hm]
  · unfold bound
    linarith only [mul_le_mul_of_nonneg_right hp (pow_pos hs 3).le]

theorem observed_step (h : Gain ν A ρ s)
    (k : Rates s τ p q t a (shiftBound A) H B D (slopeBound A ρ) Δ)
    (ho : Valid X s D) (hd : D*s ≤ 1) (hD : 0 ≤ D)
    (r : Observations ν A s x X) (hx : Window.mass x ≤ 1) (ha : A ≤ P) (hp : 7*D ≤ P)
    (he : ∀ i j, Estimate (s^4) τ (error s) f i j (g j i))
    (hl : Low s τ (shiftBound A) H B f) :
    Improved X s A ρ x ∧ Nonempty (StripStep.Readings ν P s x (centers X s)) ∧
    Step X (s^4) s τ p q t a (sensitivity s) (error s) (hessian s D)
      (amplitude s B) (shiftBound A) H B (target s B) (bound s D) g f := by
  obtain ⟨h₁,h₂⟩ := h.control ho hd hD r hx ha hp
  refine ⟨h₁,h₂,k.step ho he hl h₁.small ?_⟩
  rw [← slope_product]
  exact h₁.slope

#print axioms Gain.control
#print axioms observed_step
end Closing.Fold.Perturb

/-! The same affine expansion applies to observed links, with their
actual fast ends, and to the comparison trajectories. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox DigitsReal Nominal.Rows CarryImprovement
set_option maxHeartbeats 1600000
variable {s D w t : ℝ} {X : State} {j : Fin 4} {z : Ends}

namespace OldBounds
variable (h : Valid X s D) (hs : 0 < s)
include h hs

theorem smooth_slice {y : ℝ} (hy : |y-Tuning.center (s^4) j| ≤ RoundBox.radius (s^4) j) :
    ContDiffAt ℝ 2 (scalar X) y ∧ ‖second (scalar X) y‖ ≤ D*s^2 := by
  let L := ContinuousLinearMap.inl ℝ ℝ (Left × Right)
  have hl : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖(v,(0 : Left × Right))‖ ≤ _
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),one_mul]
  have hx : L y ∈ bset (s^4) j := ⟨hy,show ‖(0:Left × Right)‖ ≤ 1 by simp⟩
  have ha := ((h.control j).smooth _ hx).1
  have he : hessian s D*(s^4)^2 = D*s^2 := by unfold hessian;field_simp
  exact ⟨ha.comp y L.contDiff.contDiffAt,(second_pre_linear L hl ha).trans
    (((h.control j).second _ hx).1.trans_eq he)⟩

theorem displacement_jet (hw : |w| ≤ 21/10) (j : Fin 4) :
    DifferentiableAt ℝ (disp X s j) w ∧
    |deriv (disp X s j) w - slopes X s j| ≤ 5*D*s^6 := by
  let x := Tuning.chart (s^4) j w
  let a := Tuning.center (s^4) j
  let S := Metric.closedBall a (RoundBox.radius (s^4) j)
  have hr := pow_pos hs 4
  have hv := mul_pos hr (DigitsReal.width_pos j)
  have hx : |x-a| ≤ RoundBox.radius (s^4) j := by
    unfold x a
    rw [Tuning.chart,add_sub_cancel_left,abs_mul,abs_of_pos hv]
    exact mul_le_mul_of_nonneg_left hw hv.le
  have hu (y : ℝ) (hy : y ∈ S) := h.smooth_slice hs (j := j) (y := y)
    (by simpa [S,a,Metric.mem_closedBall,Real.dist_eq] using hy)
  have ha : a ∈ S := Metric.mem_closedBall_self ((abs_nonneg _).trans hx)
  have hm : x ∈ S := by simpa [S,Metric.mem_closedBall,Real.dist_eq] using hx
  have hf (y : ℝ) (hy : y ∈ S) : DifferentiableAt ℝ (fderiv ℝ (scalar X)) y :=
    ((hu y hy).1.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hd := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le hf
    (fun y hy => (hu y hy).2) ha hm
  have hb : ‖x-a‖ ≤ 5*s^4 := by
    rw [Real.norm_eq_abs]
    exact hx.trans (by unfold RoundBox.radius;linarith only
      [mul_le_mul_of_nonneg_left (Tuning.width_bounds j).2 hr.le,hr])
  have hk : 0 ≤ D*s^2 := (norm_nonneg (second (scalar X) _)).trans (hu x hm).2
  have ht := (fderiv ℝ (scalar X) x - fderiv ℝ (scalar X) a).le_opNorm (1:ℝ)
  rw [norm_one,mul_one] at ht
  have he := Tuning.chart_deriv (s^4) j w
  have hh := ((hu x hm).1.differentiableAt (by decide)).hasDerivAt
  have hc := ((hh.comp w he).sub he).div_const (s^4*width j)
  have hval : (deriv (scalar X) x*(s^4*width j)-s^4*width j)/(s^4*width j) =
      deriv (scalar X) x-1 := by apply (div_eq_iff hv.ne').mpr;ring
  rw [hval] at hc
  have hj : HasDerivAt (disp X s j) (deriv (scalar X) x-1) w := hc
  refine ⟨hj.differentiableAt,?_⟩
  rw [hj.deriv,slopes,sub_sub_sub_cancel_right,← Real.norm_eq_abs]
  exact ht.trans (hd.trans ((mul_le_mul_of_nonneg_left hb hk).trans_eq (by ring)))

theorem affine (hw : |w| ≤ 21/10) (j : Fin 4) :
    |w + disp X s j w - ((1+slopes X s j)*w + centers X s j)| ≤ 15*D*s^6 := by
  let F := fun y => disp X s j y - slopes X s j*y
  let S := Icc (-(21/10):ℝ) (21/10)
  have hu (u : ℝ) (hu : u ∈ S) : DifferentiableAt ℝ F u ∧ ‖deriv F u‖ ≤ 5*D*s^6 := by
    obtain ⟨hh,hm⟩ := h.displacement_jet hs (abs_le.mpr hu) j
    have hh' : HasDerivAt F (deriv (disp X s j) u - slopes X s j*1) u :=
      hh.hasDerivAt.sub ((hasDerivAt_id' u).const_mul _)
    exact ⟨hh'.differentiableAt,by rw [hh'.deriv,mul_one,Real.norm_eq_abs];exact hm⟩
  have he := (convex_Icc (𝕜 := ℝ) (-(21/10):ℝ) (21/10)).norm_image_sub_le_of_norm_deriv_le
    (f := F) (fun u hu' => (hu u hu').1) (fun u hu' => (hu u hu').2)
    (show (0:ℝ) ∈ S by norm_num [S]) (abs_le.mp hw)
  have hp : 0 ≤ 5*D*s^6 := (norm_nonneg _).trans (hu w (abs_le.mp hw)).2
  have hm : w + disp X s j w - ((1+slopes X s j)*w + centers X s j) = F w - F 0 := by
    unfold F centers Window.centerD
    ring
  rw [hm,← Real.norm_eq_abs]
  rw [sub_zero,Real.norm_eq_abs w] at he
  exact he.trans (by linarith only [mul_le_mul_of_nonneg_left hw hp,hp])

theorem actual (hs' : s ≤ 1) (hz : z ∈ bset (s^4) j)
    (hw : z.1 = StripOrbit.cell (s^4) j w) (ht : X.F z = StripOrbit.cell (s^4) j t) :
    |w| ≤ 21/10 ∧ |t - (w + disp X s j w)| ≤ s^6 := by
  have hr := pow_pos hs 4
  have hv := mul_pos hr (DigitsReal.width_pos j)
  have hx := hz.1
  rw [hw] at hx
  unfold StripOrbit.cell Tuning.center RoundBox.radius at hx
  rw [add_sub_cancel_left,abs_mul,abs_of_pos hv] at hx
  refine ⟨le_of_mul_le_mul_left hx hv,?_⟩
  have hu := h.end_error (by unfold sensitivity;positivity) hz
  rw [hw,ht,← StripOrbit.cell_displacement hr (scalar X) j w] at hu
  let W := disp X s j w
  have hm : s^4*width j*|t-(w+W)| ≤ sensitivity s := by
    rw [← abs_of_pos hv,← abs_mul]
    exact le_trans (le_of_eq (congrArg (fun u : ℝ => |u|) (by
      show s^4*width j*(t-(w+W)) = StripOrbit.cell (s^4) j t - StripOrbit.cell (s^4) j (w+W)
      unfold StripOrbit.cell;ring))) hu
  apply le_of_mul_le_mul_left _ hr
  refine (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hr.le (Tuning.width_bounds j).1) (abs_nonneg _)).trans (hm.trans ?_)
  rw [sensitivity,← pow_mul,← pow_add]
  exact pow_le_pow_of_le_one hs.le hs' (by decide)

end OldBounds

#print axioms OldBounds.affine
#print axioms OldBounds.actual
end Closing.Fold.Perturb

/-! Build the rough measured rounds from the actual solution at the
old links and the sharp gate readings for the low passages. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox DigitsReal Nominal.Rows CarryImprovement
set_option maxHeartbeats 1600000
variable {s D A C Δ : ℝ} {X : State} {d : Switch.Data Δ} {x : StripStep.Entry}

/-- One observed chain per digit. These hypotheses use only the old
links. At this point the new link is not defined. -/
def Tracks (d : Switch.Data Δ) (s C : ℝ) (x : StripStep.Entry) (X : State) : Prop :=
  ∀ e : Fin 4, ∃ w t : DigitsReal.V, |w 0-digit e| ≤ 8*s^4 ∧ |t 3-digit e| ≤ 8*s^4 ∧
    (∀ i : Fin 3, ∃ y ∈ Oval.component d.τ (i,e),
      StripObserved.LowError s C (Window.U x) (Window.W x) i e y (t i.castSucc) (w i.succ)) ∧
    (∀ j, ∃ z ∈ bset (s^4) j, z.1 = StripOrbit.cell (s^4) j (w j) ∧
      X.F z = StripOrbit.cell (s^4) j (t j))

def coefficients (X : State) (s : ℝ) : Three :=
  fun i => weights (slopes X s) i * ((1-s^4)/width i.succ)

structure Fine (s D A C Δ : ℝ) : Prop where
  pos : 0 < s
  small : s ≤ 1/16
  slope : D*s ≤ 1
  Dpos : 0 ≤ D
  coarse : C*s ≤ 1
  budget : 512 ≤ A
  delta : Δ ≤ 1

namespace Fine
variable (h : Fine s D A C Δ)
include h

theorem one : s ≤ 1 := by linarith [h.small]

theorem size : bound s D ≤ s^2 := by
  unfold bound
  linarith only [mul_le_mul_of_nonneg_right h.slope (sq_nonneg s)]

theorem tiny : s^2 ≤ 1/16 := by nlinarith [h.pos,h.small]

theorem limit : 8*s^4 ≤ A*s^4/32 ∧ 4*s^2 ≤ A*s^2/32 := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h.budget (show 0 ≤ s^4 by positivity),
      show 0 ≤ s^4 by positivity]
  · linarith only [mul_le_mul_of_nonneg_right h.budget (sq_nonneg s),sq_nonneg s]

theorem weights_control (ho : Valid X s D) (i : Fin 3) :
    |weights (slopes X s) i| ≤ 2 ∧
    1/4 ≤ coefficients X s i ∧ coefficients X s i ≤ 2 := by
  have hs := h.pos
  have hu (j : Fin 4) : |slopes X s j| ≤ bound s D :=
    ho.slope j _ (box_base (pow_pos hs 4) j).1
  have hp := abs_le.mp ((products hu (by linarith [h.size,h.tiny])).1 i)
  have h₁ : 1/2 ≤ weights (slopes X s) i := by linarith [h.size,h.tiny]
  have h₂ : weights (slopes X s) i ≤ 2 := by linarith [h.size,h.tiny]
  refine ⟨by rw [abs_le];constructor <;> linarith,?_⟩
  have h₃ : s^4 ≤ 1/16 := (pow_le_pow_of_le_one hs.le h.one (by decide : (2:ℕ) ≤ 4)).trans h.tiny
  have hb := Tuning.width_bounds i.succ
  have h₄ : 1/2 ≤ (1-s^4)/width i.succ := (le_div_iff₀ (DigitsReal.width_pos _)).mpr (by linarith)
  have h₅ : (1-s^4)/width i.succ ≤ 1 :=
    (div_le_iff₀ (DigitsReal.width_pos _)).mpr (by linarith [show 0 ≤ s^4 by positivity])
  exact ⟨(show (1:ℝ)/4 = 1/2*(1/2) by norm_num).trans_le
    (mul_le_mul h₁ h₄ (by norm_num) (by linarith)),
    (mul_le_of_le_one_right (by linarith : 0 ≤ weights (slopes X s) i) h₅).trans h₂⟩

theorem track (ho : Valid X s D) (j : Fin 4) (w t : ℝ)
    (ht : ∃ z ∈ bset (s^4) j, z.1 = StripOrbit.cell (s^4) j w ∧ X.F z = StripOrbit.cell (s^4) j t) :
    |t - ((1+slopes X s j)*w + centers X s j)| ≤ A*s^4/32 ∧
    |t - w - centers X s j| ≤ A*s^2/32 := by
  have hs := h.pos
  obtain ⟨z,hz,hw,ht⟩ := ht
  obtain ⟨hu,hv⟩ := ho.actual hs h.one hz hw ht
  have h₁ := ho.affine hs hu j
  have h₂ := ho.move hs (by unfold bound;have := h.Dpos; positivity) j w hu
  have h₃ : s^6 ≤ s^4 := pow_le_pow_of_le_one hs.le h.one (by decide)
  have h₄ : s^4 ≤ s^2 := pow_le_pow_of_le_one hs.le h.one (by decide)
  have h₅ := mul_le_mul_of_nonneg_right h.slope (pow_pos hs 5).le
  have h₆ := mul_le_mul_of_nonneg_right h.small (pow_pos hs 4).le
  rw [abs_le] at hv h₁ h₂
  constructor
  · apply le_trans _ h.limit.1
    rw [abs_le]
    constructor <;> linarith only [h₁,hv,h₃,h₅,h₆,pow_pos hs 4]
  · apply le_trans _ h.limit.2
    rw [abs_le]
    constructor <;> linarith only [h₂,hv,h₃,h₄,h.size]

theorem low (d : Switch.Data Δ) (ho : Valid X s D) (x : StripStep.Entry)
    (i : Fin 3) (e : Fin 4) (y : Oval.Plane) (t w : ℝ) (hy : y ∈ Oval.component d.τ (i,e))
    (he : StripObserved.LowError s C (Window.U x) (Window.W x) i e y t w) :
    |weights (slopes X s) i * (w-t-Window.inc s x i) - coefficients X s i*y.2| ≤ A*s^4/32 ∧
    |t - digit e - y.1 - Window.shift s x i| ≤ A*s^4/32 := by
  have hs := h.pos
  have ha := (d.geom.ovals (i,e)).near y hy
  have hb : |digit e| ≤ 1 := DigitsReal.digit_abs e
  have hd := (abs_add_le (digit e) y.1).trans
    (show |digit e|+|y.1| ≤ 2 by linarith [h.delta,abs_nonneg y.2])
  obtain ⟨h₁,h₂⟩ := he
  have hc : C*s^5 ≤ s^4 := by
    linarith only [mul_le_mul_of_nonneg_right h.coarse (pow_pos hs 4).le]
  rw [abs_le] at h₁ h₂
  constructor
  · have hu : |w-t-Window.inc s x i-(1-s^4)/width i.succ*y.2| ≤ 2*s^4 := by
      unfold Window.inc
      rw [abs_le]
      simp only [div_eq_mul_inv] at h₁ h₂ ⊢
      constructor <;> linarith only [h₁,h₂,hc]
    rw [coefficients,mul_assoc,← mul_sub,abs_mul]
    exact (mul_le_mul (h.weights_control ho i).1 hu (abs_nonneg _) (by norm_num)).trans
      (by linarith only [h.limit.1,pow_pos hs 4])
  · have hu : |s^4*(digit e+y.1)| ≤ s^4*2 := by
      rw [abs_mul,abs_of_pos (pow_pos hs 4)]
      exact mul_le_mul_of_nonneg_left hd (pow_pos hs 4).le
    unfold Window.shift
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hu,h₁,hc,h.limit.1,pow_pos hs 4]

theorem readings (ho : Valid X s D) (r : Tracks d s C x X) :
    Nonempty (Observations d.τ A s x X) := by
  classical
  refine ⟨⟨coefficients X s,fun i => (h.weights_control ho i).2,?_⟩⟩
  intro e
  apply Classical.choice
  obtain ⟨w,t,h₁,h₂,h₃,h₄⟩ := r e
  choose y hy he using h₃
  let b := Window.inc s x
  let v := centers X s
  let u := slopes X s
  refine ⟨⟨y,hy,w,t,(fun j => t j - ((1+u j)*w j + v j)),
    (fun i => w i.succ-t i.castSucc-b i),h₁.trans h.limit.1,h₂.trans h.limit.1,?_,
    fun j => (h.track ho j _ _ (h₄ j)).1,fun j => (h.track ho j _ _ (h₄ j)).2,?_,
    fun i => (h.low d ho x i e _ _ _ (hy i) (he i)).1,
    fun i => (h.low d ho x i e _ _ _ (hy i) (he i)).2⟩⟩
  · intro j
    unfold u v
    ring
  · intro i
    unfold b
    ring

end Fine

#print axioms Fine.readings
end Closing.Fold.Perturb
